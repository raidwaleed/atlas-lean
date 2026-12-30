/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.CholeskyBackwardError
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
import CSLibExt.Algorithms.Lean.Numerical.GaussianEliminationBackwardError
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A Demmel-style condition for floating-point Cholesky factorization to succeed

Let `A` be a real symmetric positive definite `n × n` matrix, let `u = 2^(-p)` with
`(n + 1) u < 1/2`, and let `γ = γₙ₊₁ = (n + 1) u / (1 - (n + 1) u)`. If every real eigenvalue of
`H = D⁻¹ A D⁻¹`, `D = diag(√(A i i))`, is greater than `n γ / (1 - γ)`, then Cholesky
factorization of `A` in `p`-bit binary floating point (round to nearest, ties to even, unbounded
exponent) runs to completion with every pivot positive: some `R` satisfies `IsFlCholesky p A R`.

## Main results

* `exists_isFlCholesky_of_forall_mem_spectrum_lt`, in the namespace
  `Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError`: the condition above.

## Proof

The Cholesky recurrences always have a solution `R`, with pivots of either sign, because each row
depends only on the rows above it. The pivots are positive by strong induction. Suppose that the
pivots before `j` are positive and pivot `j` is not. Put `S i = ∑_{k<j} R(k, i)²`.

* For `i < j` and `i ≤ l`, the number `∑_{k<j} R(k, i) R(k, l)` differs from `A(i, l)` by at most
  `γ ∑_{k<j} |R(k, i)| |R(k, l)|`; in particular `(1 - γ) S i ≤ A(i, i)`. The failed pivot gives
  only the one-sided bound `A(j, j) ≤ (1 + γ) S j`.
* The first `j` rows of `R` annihilate some `x ≠ 0` that vanishes beyond `j`. By the previous
  bounds and the Cauchy–Schwarz inequality in each row,
  `xᵀ A x ≤ n γ ∑ᵢ S i xᵢ² + (A(j, j) - (1 + γ) S j) xⱼ²`.
* The eigenvalue condition, tested on the `j`-th basis vector, gives `n γ < 1 - γ`. With it, the
  right side is at most `(n γ / (1 - γ)) ∑ᵢ A(i, i) xᵢ²`, whether or not `(1 - γ) S j ≤ A(j, j)`.
* The eigenvalue condition, tested on `D x`, gives `xᵀ A x > (n γ / (1 - γ)) ∑ᵢ A(i, i) xᵢ²`, a
  contradiction.

## References

* [J. W. Demmel, *On floating point errors in Cholesky* (Lemma 2.1, pp. 2–3, and Theorem 3.2,
  p. 6)][demmel1989cholesky]
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError

open Finset Matrix Cslib.Algorithms.Lean.FloatingPoint
  Cslib.Algorithms.Lean.FloatingPoint.DotProductError
  Cslib.Algorithms.Lean.FloatingPoint.LUBackwardError
  Cslib.Algorithms.Lean.FloatingPoint.GaussianEliminationBackwardError

/-! ## The recurrences have a solution -/

/-- The accumulated value `subDotFl p c a b m` depends only on the first `m` terms of `a`, `b`. -/
private theorem subDotFl_congr (p : ℕ) (c : ℝ) {a a' b b' : ℕ → ℝ} {m : ℕ}
    (ha : ∀ k < m, a k = a' k) (hb : ∀ k < m, b k = b' k) :
    subDotFl p c a b m = subDotFl p c a' b' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [subDotFl, subDotFl, ih (fun k hk => ha k (by omega)) (fun k hk => hb k (by omega)),
      ha m (by omega), hb m (by omega)]

/-- One sweep of the Cholesky recurrences: every entry is recomputed from the entries of `R`. -/
private noncomputable def cholStep (p : ℕ) {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if j < i then 0
  else if i = j then fl p √(subDotFl p (A i i) (colSeq R i) (colSeq R i) i)
  else fl p (subDotFl p (A i j) (colSeq R i) (colSeq R j) i /
    fl p √(subDotFl p (A i i) (colSeq R i) (colSeq R i) i))

/-- Row `i` of `cholStep p A R` depends only on the rows of `R` above row `i`. -/
private theorem cholStep_congr (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {R R' : Matrix (Fin n) (Fin n) ℝ} {i : Fin n} (h : ∀ k l, k < i → R k l = R' k l)
    (j : Fin n) : cholStep p A R i j = cholStep p A R' i j := by
  have hcol : ∀ l : Fin n, ∀ k < (i : ℕ), colSeq R l k = colSeq R' l k := fun l k hk => by
    simp only [colSeq, hk.trans i.isLt, dite_true]
    exact h _ _ hk
  unfold cholStep
  rw [subDotFl_congr p (A i i) (hcol i) (hcol i), subDotFl_congr p (A i j) (hcol i) (hcol j)]

/-- **The Cholesky recurrences have a solution**, for every matrix `A`: an upper triangular matrix
whose entries satisfy the formulas of `IsFlCholesky`, the sign of the pivots being left open. -/
private theorem exists_recurrence (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, (∀ i j, j < i → R i j = 0) ∧
      (∀ j, R j j = fl p √(subDotFl p (A j j) (colSeq R j) (colSeq R j) j)) ∧
      ∀ i j, i < j → R i j = fl p (subDotFl p (A i j) (colSeq R i) (colSeq R j) i / R i i) := by
  have key : ∀ m : ℕ, ∀ i j : Fin n, (i : ℕ) < m →
      cholStep p A ((cholStep p A)^[m] 0) i j = (cholStep p A)^[m] 0 i j := by
    intro m
    induction m with
    | zero => exact fun i j h => absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro i j hi
      rw [Function.iterate_succ_apply']
      exact cholStep_congr p A (fun k l hk => ih k l (by have : (k : ℕ) < i := hk; omega)) j
  obtain ⟨R, hR⟩ : ∃ R, cholStep p A R = R := by
    refine ⟨(cholStep p A)^[n] 0, ?_⟩
    ext i j
    exact key n i j i.isLt
  have hdiag : ∀ j, R j j = fl p √(subDotFl p (A j j) (colSeq R j) (colSeq R j) j) := fun j => by
    conv_lhs => rw [← hR]
    simp [cholStep]
  refine ⟨R, fun i j h => ?_, hdiag, fun i j h => ?_⟩
  · rw [← hR]
    simp [cholStep, h]
  · conv_lhs => rw [← hR]
    rw [cholStep, ite_eq_right h.not_gt, ite_eq_right h.ne, ← hdiag i]

/-! ## Entrywise relations between the computed factor and the matrix -/

/-- **Residual bound for one square root step.** If `ŝ = subDotFl p c a b m` is positive,
`r̂ = fl(√ŝ)` and `(m + 2) u < 1`, then
`|c - ∑_{k<m} aₖ bₖ - r̂²| ≤ γₘ₊₂ (∑_{k<m} |aₖ bₖ| + |r̂²|)`. -/
private theorem abs_sub_sum_sub_sqrt_mul_self_le {p : ℕ} (c : ℝ) (a b : ℕ → ℝ) (m : ℕ)
    (hs : 0 < subDotFl p c a b m) (hm : ((m + 2 : ℕ) : ℝ) * 2 ^ (-(p : ℤ)) < 1) :
    |c - ∑ k ∈ range m, a k * b k - fl p √(subDotFl p c a b m) * fl p √(subDotFl p c a b m)| ≤
      gamma p (m + 2) * (∑ k ∈ range m, |a k * b k| +
        |fl p √(subDotFl p c a b m) * fl p √(subDotFl p c a b m)|) := by
  have hu : (0 : ℝ) < 2 ^ (-(p : ℤ)) := two_zpow_pos _
  have hm' : ((m : ℝ) + 2) * 2 ^ (-(p : ℤ)) < 1 := by exact_mod_cast hm
  have hmu : 0 ≤ (m : ℝ) * 2 ^ (-(p : ℤ)) := by positivity
  have h0 : (m : ℝ) * 2 ^ (-(p : ℤ)) < 1 := by linarith
  have h2 : ((1 + 1 : ℕ) : ℝ) * 2 ^ (-(p : ℤ)) < 1 := by push_cast; linarith
  have h1 : (2 : ℝ) ^ (-(p : ℤ)) < 1 := by linarith
  have key := abs_subDotFl_add_sum_sub_le (p := p) c a b m h0
  have hroot := abs_fl_sub_le_gamma_one_mul h1 √(subDotFl p c a b m)
  have hsq := Real.mul_self_sqrt hs.le
  have hγm : 0 ≤ (gamma p m : ℝ) := gamma_nonneg h0
  have hγ1 : 0 ≤ (gamma p 1 : ℝ) := gamma_nonneg (by simpa using h1)
  have hγ2 := one_add_gamma_mul_le (K := ℝ) (p := p) (a := 1) (b := 1) h2
  have hγ := one_add_gamma_mul_le (K := ℝ) (p := p) (a := m) (b := 2) hm
  have hmono := gamma_mono (K := ℝ) (p := p) (Nat.le_add_right m 2) hm
  have hP : 0 ≤ ∑ k ∈ range m, |a k * b k| := sum_nonneg fun _ _ => abs_nonneg _
  have hsqrt := Real.sqrt_nonneg (subDotFl p c a b m)
  generalize √(subDotFl p c a b m) = q at *
  generalize fl p q = r at *
  generalize subDotFl p c a b m = s at *
  generalize ∑ k ∈ range m, |a k * b k| = P at *
  generalize ∑ k ∈ range m, a k * b k = S at *
  norm_num at hγ2
  have hr : 0 ≤ |r| := abs_nonneg r
  have hrr : |r * r| = |r| * |r| := abs_mul r r
  have hq : q ≤ (1 + gamma p 1) * |r| := by
    have := abs_le.1 hroot
    have := le_abs_self r
    linarith
  -- the rounded square root, squared, against the pivot
  have hd : |r * r - s| ≤ gamma p 2 * (|r| * |r|) := by
    have h3 : |r + q| ≤ (2 + gamma p 1) * |r| := by
      refine (abs_add_le r q).trans ?_
      rw [abs_of_nonneg hsqrt]
      linarith
    calc |r * r - s| = |r - q| * |r + q| := by rw [← hsq, ← abs_mul]; ring_nf
      _ ≤ gamma p 1 * |r| * ((2 + gamma p 1) * |r|) := by gcongr
      _ = ((1 + gamma p 1) * (1 + gamma p 1) - 1) * (|r| * |r|) := by ring
      _ ≤ gamma p 2 * (|r| * |r|) := by gcongr; linarith
  have hs' : |s| ≤ (1 + gamma p 2) * (|r| * |r|) := by
    have := abs_sub_abs_le_abs_sub s (r * r)
    rw [abs_sub_comm] at this
    linarith
  rw [hrr]
  calc |c - S - r * r| = |(s + S - c) + (r * r - s)| := by rw [← abs_neg]; ring_nf
    _ ≤ |s + S - c| + |r * r - s| := abs_add_le _ _
    _ ≤ gamma p m * (P + |s|) + gamma p 2 * (|r| * |r|) := by gcongr
    _ ≤ gamma p m * (P + (1 + gamma p 2) * (|r| * |r|)) + gamma p 2 * (|r| * |r|) := by gcongr
    _ = gamma p m * P + ((1 + gamma p m) * (1 + gamma p 2) - 1) * (|r| * |r|) := by ring
    _ ≤ gamma p (m + 2) * P + gamma p (m + 2) * (|r| * |r|) := by gcongr; linarith
    _ = _ := by ring

/-- Sums over the first `m` padded column entries are sums over the rows above row `m`. -/
private theorem sum_range_colSeq {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (g : ℝ → ℝ)
    (i l m : Fin n) : ∑ k ∈ range m, g (colSeq R i k * colSeq R l k) =
      ∑ k ∈ Iio m, g (R k i * R k l) := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, sum_map]
  exact sum_congr rfl fun k _ => by simp [colSeq]

/-- If `f` vanishes beyond `i < j`, its sum over the indices below `j` stops at `i`. -/
private theorem sum_Iio_eq_add {n : ℕ} {i j : Fin n} (hij : i < j) (f : Fin n → ℝ)
    (hf : ∀ k, i < k → f k = 0) : ∑ k ∈ Iio j, f k = ∑ k ∈ Iio i, f k + f i := by
  rw [← sum_subset (s₁ := Iic i) (fun k hk => mem_Iio.2 ((mem_Iic.1 hk).trans_lt hij))
    fun k _ hk => hf k (not_le.1 fun h => hk (mem_Iic.2 h)), ← insert_Iio,
    sum_insert (by simp), add_comm]

/-- **Entrywise residual of the completed rows.** Let `R` satisfy the Cholesky recurrences for `A`,
let `(n + 1) u < 1`, and let row `i < j` have a positive pivot. Then for `i ≤ l`,
`|∑_{k<j} R(k, i) R(k, l) - A(i, l)| ≤ γₙ₊₁ ∑_{k<j} |R(k, i)| |R(k, l)|`. -/
private theorem abs_sum_Iio_sub_le {p n : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ}
    (hu : ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) < 1) (h0 : ∀ i j, j < i → R i j = 0)
    (hd : ∀ j, R j j = fl p √(subDotFl p (A j j) (colSeq R j) (colSeq R j) j))
    (ho : ∀ i j, i < j → R i j = fl p (subDotFl p (A i j) (colSeq R i) (colSeq R j) i / R i i))
    {i l j : Fin n} (hij : i < j) (hil : i ≤ l)
    (hpos : 0 < subDotFl p (A i i) (colSeq R i) (colSeq R i) i) :
    |∑ k ∈ Iio j, R k i * R k l - A i l| ≤
      gamma p (n + 1) * ∑ k ∈ Iio j, |R k i| * |R k l| := by
  have hu0 : (0 : ℝ) < 2 ^ (-(p : ℤ)) := two_zpow_pos _
  have hn : ((n + 1 : ℕ) : ℝ) * 2 ^ (-(p : ℤ)) < 1 := by exact_mod_cast hu
  have hle : ∀ m : ℕ, m ≤ n + 1 → (m : ℝ) * 2 ^ (-(p : ℤ)) < 1 := fun m hm => by
    have : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hm
    nlinarith
  have hi : (i : ℕ) < n := i.isLt
  have habs : ∑ k ∈ Iio j, |R k i| * |R k l| = ∑ k ∈ Iio j, |R k i * R k l| :=
    sum_congr rfl fun k _ => (abs_mul _ _).symm
  have hz : ∀ k, i < k → R k i * R k l = 0 := fun k hk => by rw [h0 k i hk, zero_mul]
  rw [habs, sum_Iio_eq_add hij _ hz, sum_Iio_eq_add hij _ fun k hk => by rw [hz k hk, abs_zero],
    ← sum_range_colSeq R (fun t => t), ← sum_range_colSeq R (fun t => |t|)]
  have hP : 0 ≤ ∑ k ∈ range i, |colSeq R i k * colSeq R l k| + |R i i * R i l| :=
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  have hrw : ∀ S : ℝ, |S + R i i * R i l - A i l| = |A i l - S - R i i * R i l| := fun S => by
    rw [← abs_neg]; ring_nf
  rw [hrw]
  rcases hil.eq_or_lt with rfl | hlt
  · have key := abs_sub_sum_sub_sqrt_mul_self_le (A i i) (colSeq R i) (colSeq R i) i hpos
      (hle _ (by omega))
    rw [← hd i] at key
    exact key.trans (mul_le_mul_of_nonneg_right (gamma_mono (by omega) hn) hP)
  · have hne : R i i ≠ 0 := fun h => by
      have h1 : (2 : ℝ) ^ (-(p : ℤ)) < 1 := by simpa using hle 1 (by omega)
      have h2 := abs_fl_sub_le (p := p) √(subDotFl p (A i i) (colSeq R i) (colSeq R i) i)
      have h3 := Real.sqrt_pos.2 hpos
      rw [← hd i, h, zero_sub, abs_neg, abs_of_pos h3] at h2
      nlinarith
    have key := abs_sub_sum_sub_mul_le (p := p) (A i l) (R i i) (colSeq R i) (colSeq R l) i hne
      (hle _ (by omega))
    rw [← ho i l hlt] at key
    exact key.trans (mul_le_mul_of_nonneg_right (gamma_mono (by omega) hn) hP)

/-- **A failed pivot bounds its diagonal entry.** If `m u < 1`, `γₘ ≤ 1`, and `aₖ bₖ ≥ 0` for
`k < m`,
nonnegative and `subDotFl p c a b m ≤ 0`, then `c ≤ (1 + γₘ) ∑_{k<m} aₖ bₖ`. -/
private theorem le_one_add_gamma_mul_sum_of_subDotFl_nonpos {p : ℕ} {c : ℝ} {a b : ℕ → ℝ} {m : ℕ}
    (hm : (m : ℝ) * 2 ^ (-(p : ℤ)) < 1) (hγ : (gamma p m : ℝ) ≤ 1)
    (hab : ∀ k ∈ range m, 0 ≤ a k * b k) (hs : subDotFl p c a b m ≤ 0) :
    c ≤ (1 + gamma p m) * ∑ k ∈ range m, a k * b k := by
  have key := abs_subDotFl_add_sum_sub_le (p := p) c a b m hm
  rw [sum_congr rfl fun k hk => abs_of_nonneg (hab k hk), abs_of_nonpos hs] at key
  have := (abs_le.1 key).1
  nlinarith [mul_nonneg (sub_nonneg.2 hγ) (neg_nonneg.2 hs)]

/-! ## The quadratic form at a failed pivot -/

/-- The first `j` rows of a square matrix have a common nonzero kernel vector supported on the
indices up to `j`. -/
private theorem exists_kernel_vector {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ (∀ i, j < i → x i = 0) ∧ ∀ k < j, ∑ i, R k i * x i = 0 := by
  let M : Matrix (Fin n) (Fin n) ℝ := fun k i =>
    if k < j then R k i else if k = j then 0 else if k = i then 1 else 0
  obtain ⟨x, hx, hM⟩ := exists_mulVec_eq_zero_iff.2
    (det_eq_zero_of_row_eq_zero (A := M) j fun i => by simp [M])
  refine ⟨x, hx, fun i hi => ?_, fun k hk => ?_⟩
  · simpa [mulVec, dotProduct, M, hi.not_gt, hi.ne'] using congrFun hM i
  · simpa [mulVec, dotProduct, M, hk] using congrFun hM k

/-- **The quadratic form of `A` on the kernel vector.** Let `A` be symmetric, let `γ ≥ 0` with
`n γ < 1 - γ`, and let `x` vanish beyond `j` and be annihilated by the first `j` rows of `R`.
Suppose that `|∑_{k<j} R(k, i) R(k, l) - A(i, l)| ≤ γ ∑_{k<j} |R(k, i)| |R(k, l)|` for `i < j` and
`i ≤ l`, and that `A(j, j) ≤ (1 + γ) ∑_{k<j} R(k, j)²`. Then
`xᵀ A x ≤ (n γ / (1 - γ)) ∑ᵢ A(i, i) xᵢ²`. -/
private theorem sum_sum_mul_mul_le {n : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ} {j : Fin n}
    {x : Fin n → ℝ} {γ : ℝ} (hA : ∀ i l, A i l = A l i) (hγ : 0 ≤ γ) (hnγ : n * γ < 1 - γ)
    (hx : ∀ i, j < i → x i = 0) (hker : ∀ k < j, ∑ i, R k i * x i = 0)
    (hent : ∀ i l, i < j → i ≤ l →
      |∑ k ∈ Iio j, R k i * R k l - A i l| ≤ γ * ∑ k ∈ Iio j, |R k i| * |R k l|)
    (hj : A j j ≤ (1 + γ) * ∑ k ∈ Iio j, R k j * R k j) :
    ∑ i, ∑ l, x i * A i l * x l ≤ n * γ / (1 - γ) * ∑ i, A i i * x i ^ 2 := by
  set S : Fin n → ℝ := fun i => ∑ k ∈ Iio j, R k i * R k i with hS
  have hS0 : ∀ i, 0 ≤ S i := fun i => sum_nonneg fun k _ => mul_self_nonneg _
  have hγ1 : 0 < 1 - γ := lt_of_le_of_lt (by positivity) hnγ
  have hGS : ∀ i, ∑ k ∈ Iio j, |R k i| * |R k i| = S i := fun i =>
    sum_congr rfl fun k _ => abs_mul_abs_self _
  -- each term of the form against the exact product of the computed rows
  have hpair : ∀ i l, x i * A i l * x l ≤ x i * (∑ k ∈ Iio j, R k i * R k l) * x l +
      γ * (|x i| * (∑ k ∈ Iio j, |R k i| * |R k l|) * |x l|) +
      if i = j then (if l = j then (A j j - (1 + γ) * S j) * x j ^ 2 else 0) else 0 := by
    intro i l
    by_cases hi : j < i
    · simp [hx i hi, hi.ne']
    by_cases hl : j < l
    · simp [hx l hl, hl.ne']
    by_cases hil : i = j ∧ l = j
    · obtain ⟨hi', hl'⟩ := hil
      rw [hi', hl']
      have h1 : |x j| * S j * |x j| = S j * x j ^ 2 := by
        rw [mul_right_comm, abs_mul_abs_self]; ring
      rw [ite_eq_left rfl, ite_eq_left rfl, hGS, h1]
      exact le_of_eq (by simp only [hS]; ring)
    have hE : |∑ k ∈ Iio j, R k i * R k l - A i l| ≤ γ * ∑ k ∈ Iio j, |R k i| * |R k l| := by
      rcases le_total i l with h | h
      · refine hent i l (lt_of_le_of_ne (not_lt.1 hi) fun hij => hil ⟨hij, ?_⟩) h
        exact le_antisymm (not_lt.1 hl) (hij ▸ h)
      · have := hent l i (lt_of_le_of_ne (not_lt.1 hl) fun hlj => hil ⟨?_, hlj⟩) h
        · simpa only [mul_comm, hA i l] using this
        · exact le_antisymm (not_lt.1 hi) (hlj ▸ h)
    have hif : (if i = j then (if l = j then (A j j - (1 + γ) * S j) * x j ^ 2 else 0) else 0) =
        0 := by
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hil
      · rfl
      · rfl
    rw [hif, add_zero]
    generalize ∑ k ∈ Iio j, R k i * R k l = B at *
    generalize ∑ k ∈ Iio j, |R k i| * |R k l| = G at *
    have h1 : x i * (A i l - B) * x l ≤ |x i| * (γ * G) * |x l| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_sub_comm]
      gcongr
    linarith
  -- the exact product vanishes on the kernel vector
  have hB : ∀ i, ∑ l, x i * (∑ k ∈ Iio j, R k i * R k l) * x l = 0 := fun i => by
    have h1 : ∀ l, x i * (∑ k ∈ Iio j, R k i * R k l) * x l =
        ∑ k ∈ Iio j, x i * R k i * (R k l * x l) := fun l => by
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl fun l _ => h1 l, sum_comm]
    exact sum_eq_zero fun k hk => by rw [← mul_sum, hker k (mem_Iio.1 hk), mul_zero]
  -- Cauchy–Schwarz in each row
  have hG : ∑ i, ∑ l, |x i| * (∑ k ∈ Iio j, |R k i| * |R k l|) * |x l| ≤
      n * ∑ i, S i * x i ^ 2 := by
    have h1 : ∑ i, ∑ l, |x i| * (∑ k ∈ Iio j, |R k i| * |R k l|) * |x l| =
        ∑ k ∈ Iio j, (∑ i, |R k i| * |x i|) ^ 2 := by
      have h2 : ∀ i l, |x i| * (∑ k ∈ Iio j, |R k i| * |R k l|) * |x l| =
          ∑ k ∈ Iio j, (|R k i| * |x i|) * (|R k l| * |x l|) := fun i l => by
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun k _ => by ring
      simp_rw [h2, sq, sum_mul_sum]
      exact (sum_congr rfl fun i _ => sum_comm).trans sum_comm
    have h3 : n * ∑ i, S i * x i ^ 2 = ∑ k ∈ Iio j, n * ∑ i, (|R k i| * |x i|) ^ 2 := by
      rw [← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [hS, sum_mul]
      exact sum_congr rfl fun k _ => by rw [mul_pow, sq_abs, sq_abs]; ring
    rw [h1, h3]
    exact sum_le_sum fun k _ => by
      simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |R k i| * |x i|)
  -- the columns of the factor against the diagonal of the matrix
  have hcol : ∀ i, n * γ * (S i * x i ^ 2) +
      (if i = j then (A j j - (1 + γ) * S j) * x j ^ 2 else 0) ≤
      n * γ / (1 - γ) * (A i i * x i ^ 2) := by
    intro i
    have hc : 0 ≤ (n : ℝ) * γ := by positivity
    rcases lt_trichotomy i j with h | rfl | h
    · rw [ite_eq_right h.ne, add_zero]
      have h1 := hent i i h le_rfl
      rw [hGS] at h1
      have h2 : S i * (1 - γ) ≤ A i i := by
        have := (abs_le.1 h1).2
        simp only [hS] at this ⊢
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ1]
      calc n * γ * (S i * x i ^ 2) * (1 - γ) = n * γ * (S i * (1 - γ) * x i ^ 2) := by ring
        _ ≤ n * γ * (A i i * x i ^ 2) := by gcongr
    · rw [ite_eq_left rfl]
      have h1 : n * γ * S i + (A i i - (1 + γ) * S i) ≤ n * γ / (1 - γ) * A i i := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hγ1]
        change A i i ≤ (1 + γ) * S i at hj
        rcases le_total (S i * (1 - γ)) (A i i) with h | h
        · nlinarith [mul_le_mul_of_nonneg_left h hc, mul_nonneg hγ1.le (sub_nonneg.2 hj)]
        · nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hnγ.le),
            mul_nonneg hγ (mul_nonneg hγ1.le (hS0 i))]
      calc n * γ * (S i * x i ^ 2) + (A i i - (1 + γ) * S i) * x i ^ 2 =
            (n * γ * S i + (A i i - (1 + γ) * S i)) * x i ^ 2 := by ring
        _ ≤ n * γ / (1 - γ) * A i i * x i ^ 2 := by gcongr
        _ = _ := by ring
    · simp [hx i h, h.ne']
  calc ∑ i, ∑ l, x i * A i l * x l ≤ ∑ i, ∑ l, (x i * (∑ k ∈ Iio j, R k i * R k l) * x l +
        γ * (|x i| * (∑ k ∈ Iio j, |R k i| * |R k l|) * |x l|) +
        if i = j then (if l = j then (A j j - (1 + γ) * S j) * x j ^ 2 else 0) else 0) :=
        sum_le_sum fun i _ => sum_le_sum fun l _ => hpair i l
    _ = γ * ∑ i, ∑ l, |x i| * (∑ k ∈ Iio j, |R k i| * |R k l|) * |x l| +
        (A j j - (1 + γ) * S j) * x j ^ 2 := by
      simp only [sum_add_distrib, hB, ← mul_sum]
      simp
    _ ≤ γ * (n * ∑ i, S i * x i ^ 2) + (A j j - (1 + γ) * S j) * x j ^ 2 := by gcongr
    _ = ∑ i, (n * γ * (S i * x i ^ 2) +
        if i = j then (A j j - (1 + γ) * S j) * x j ^ 2 else 0) := by
      rw [sum_add_distrib, ← mul_sum]
      simp
      ring
    _ ≤ ∑ i, n * γ / (1 - γ) * (A i i * x i ^ 2) := sum_le_sum fun i _ => hcol i
    _ = _ := (mul_sum _ _ _).symm

/-! ## The eigenvalue condition as a quadratic form -/

/-- **The scaled eigenvalue condition on vectors.** Let `A` be positive definite and let every real
eigenvalue of `D⁻¹ A D⁻¹`, `D = diag(√(A i i))`, be greater than `c`. Then
`c ∑ᵢ A(i, i) xᵢ² < xᵀ A x` for every `x ≠ 0`. -/
private theorem mul_sum_lt_of_forall_mem_spectrum_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {c : ℝ}
    (hH : ∀ μ ∈ spectrum ℝ
      (diagonal (fun i => (√(A i i))⁻¹) * A * diagonal (fun i => (√(A i i))⁻¹)), c < μ)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    c * ∑ i, A i i * x i ^ 2 < ∑ i, ∑ l, x i * A i l * x l := by
  set d : Fin n → ℝ := fun i => (√(A i i))⁻¹ with hd
  have hr : ∀ i, 0 < √(A i i) := fun i => Real.sqrt_pos.2 hA.diag_pos
  have hHerm : (diagonal d * A * diagonal d).IsHermitian := by
    simpa using isHermitian_mul_mul_conjTranspose (diagonal d) hA.isHermitian
  have hK : (diagonal d * A * diagonal d - algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) c).PosDef := by
    have hKh : (diagonal d * A * diagonal d -
        algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) c).IsHermitian :=
      hHerm.sub (by rw [algebraMap_eq_diagonal]; exact isHermitian_diagonal _)
    refine hKh.posDef_iff_eigenvalues_pos.2 fun i => ?_
    have h1 := hKh.eigenvalues_mem_spectrum_real i
    rw [← spectrum.sub_singleton_eq, Set.sub_singleton] at h1
    obtain ⟨μ, hμ, h2⟩ := h1
    have := hH μ hμ
    simp only at h2
    linarith
  have hy : (fun i => √(A i i) * x i) ≠ 0 := fun h => hx <| funext fun i => by
    simpa [(hr i).ne'] using congrFun h i
  have key := hK.dotProduct_mulVec_pos hy
  have h1 : ∀ i, d i * √(A i i) = 1 := fun i => inv_mul_cancel₀ (hr i).ne'
  have h2 : star (fun i => √(A i i) * x i) ⬝ᵥ
      ((diagonal d * A * diagonal d) *ᵥ fun i => √(A i i) * x i) =
      ∑ i, ∑ l, x i * A i l * x l := by
    simp only [dotProduct, mulVec, mul_diagonal, diagonal_mul, mul_sum, star_trivial]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    calc √(A i i) * x i * (d i * A i l * d l * (√(A l l) * x l)) =
          (d i * √(A i i)) * (d l * √(A l l)) * (x i * A i l * x l) := by ring
      _ = _ := by rw [h1, h1, one_mul, one_mul]
  have h3 : star (fun i => √(A i i) * x i) ⬝ᵥ
      ((algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) c) *ᵥ fun i => √(A i i) * x i) =
      c * ∑ i, A i i * x i ^ 2 := by
    rw [algebraMap_eq_diagonal, mul_sum]
    simp only [dotProduct, mulVec_diagonal, star_trivial]
    refine sum_congr rfl fun i _ => ?_
    have := Real.mul_self_sqrt (hA.diag_pos (i := i)).le
    simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    linear_combination c * x i ^ 2 * this
  rw [sub_mulVec, dotProduct_sub, h2, h3] at key
  linarith

/-- **Demmel's condition for floating-point Cholesky factorization to succeed.** Let $n$ and $p$
be natural numbers, let $u = 2^{-p}$, suppose that $(n + 1) u < 1/2$, and let
$\gamma_{n+1} = (n + 1) u / (1 - (n + 1) u)$. Let $\mathrm{fl}$ round each real number to nearest,
ties to even, to a binary floating-point number with a $p$-bit significand and unbounded exponent.
Let $A = (a_{ij})$ be a real symmetric positive definite $n \times n$ matrix, let
$D = \operatorname{diag}(a_{11}^{1/2}, \dots, a_{nn}^{1/2})$ and let $H = D^{-1} A D^{-1}$.
Suppose that every real eigenvalue of $H$ is greater than
$n \gamma_{n+1} / (1 - \gamma_{n+1})$.

Then Cholesky factorization of $A$ in this arithmetic runs to completion without taking the square
root of a nonpositive pivot: there is a real $n \times n$ matrix $\hat R = (\hat r_{ij})$ such
that, with indices $1, \dots, n$ and, for $i \le j$, with $s_{ij}$ the number obtained from
$a_{ij}$ by subtracting the rounded products $\mathrm{fl}(\hat r_{ki} \hat r_{kj})$ for
$k = 1, \dots, i - 1$, one at a time in increasing order of $k$, rounding with $\mathrm{fl}$ after
each subtraction: $\hat r_{ij} = 0$ for $i > j$, and for every $j$, $s_{jj} > 0$,
$\hat r_{jj} = \mathrm{fl}(\sqrt{s_{jj}})$ and $\hat r_{ij} = \mathrm{fl}(s_{ij} / \hat r_{ii})$
for $i < j$.

Source: [J. W. Demmel, *On floating point errors in Cholesky* (Lemma 2.1, pp. 2–3, and Theorem 3.2,
p. 6)][demmel1989cholesky] states that the factorization succeeds when every eigenvalue of the
matrix scaled to unit diagonal exceeds $\varepsilon \chi (n^2 + n)$, where
$\chi = (1 - (n - 1) \varepsilon)^{-1}$ and $\varepsilon$ bounds the relative error of each
operation (here $u$); its argument keeps only the terms of first order in $\varepsilon$. The source
does not prove this threshold, or its own, exactly in this arithmetic. -/
public theorem exists_isFlCholesky_of_forall_mem_spectrum_lt {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hu : ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) < 1 / 2)
    (hH : ∀ μ ∈ spectrum ℝ
        (diagonal (fun i => (√(A i i))⁻¹) * A * diagonal (fun i => (√(A i i))⁻¹)),
      (n : ℝ) * gamma p (n + 1) / (1 - gamma p (n + 1)) < μ) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, IsFlCholesky p A R := by
  have hu0 : (0 : ℝ) < 2 ^ (-(p : ℤ)) := two_zpow_pos _
  have hu1 : ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) < 1 := by linarith
  have hn : ((n + 1 : ℕ) : ℝ) * 2 ^ (-(p : ℤ)) < 1 := by exact_mod_cast hu1
  have hγ0 : 0 ≤ (gamma p (n + 1) : ℝ) := gamma_nonneg hn
  have hγ1 : (gamma p (n + 1) : ℝ) < 1 := by
    unfold gamma
    push_cast
    rw [div_lt_one (by linarith)]
    linarith
  obtain ⟨R, h0, hd, ho⟩ := exists_recurrence p A
  refine ⟨R, ⟨fun i j h => h0 i j h, fun j => ?_, hd, ho⟩⟩
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_contra hneg
    have hjn : (j : ℕ) ≤ n + 1 := by omega
    have hju : ((j : ℕ) : ℝ) * 2 ^ (-(p : ℤ)) < 1 := by
      have : ((j : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hjn
      nlinarith
    have hmono := gamma_mono (K := ℝ) (p := p) hjn hn
    have hAjj := hA.diag_pos (i := j)
    -- the threshold is less than `1`, a diagonal entry of the scaled matrix
    have hnγ : (n : ℝ) * gamma p (n + 1) < 1 - gamma p (n + 1) := by
      have h1 := mul_sum_lt_of_forall_mem_spectrum_lt hA hH (x := Pi.single j 1) (by simp)
      have h2 : (n : ℝ) * gamma p (n + 1) / (1 - gamma p (n + 1)) * A j j < 1 * A j j := by
        simpa [Pi.single_apply, ite_pow] using h1
      exact (div_lt_one (by linarith)).1 (lt_of_mul_lt_mul_right h2 hAjj.le)
    have hj : A j j ≤ (1 + gamma p (n + 1)) * ∑ k ∈ Iio j, R k j * R k j := by
      have h1 := le_one_add_gamma_mul_sum_of_subDotFl_nonpos hju (hmono.trans hγ1.le)
        (fun k _ => mul_self_nonneg (colSeq R j k)) (not_lt.1 hneg)
      rw [sum_range_colSeq R (fun t => t)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
      exact sum_nonneg fun k _ => mul_self_nonneg _
    obtain ⟨x, hx, hsupp, hker⟩ := exists_kernel_vector R j
    refine absurd (mul_sum_lt_of_forall_mem_spectrum_lt hA hH hx) (not_lt.2 ?_)
    exact sum_sum_mul_mul_le (fun i l => by simpa using (hA.isHermitian.apply i l).symm) hγ0 hnγ
      hsupp hker (fun i l hij hil => abs_sum_Iio_sub_le hu1 h0 hd ho hij hil (ih i hij)) hj

end Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError
