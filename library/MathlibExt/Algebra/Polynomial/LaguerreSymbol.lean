/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.BinomialInversion

/-!
# The Laguerre diagonal operator and its formal symbol

The polynomial variable is `X`. In `PowerSeries ℝ[X]` the independent variable `PowerSeries.X`
is denoted by `y` in the formulas. All comparisons of series take place in a fixed degree.
-/

noncomputable section

namespace MathlibExt

open Polynomial Finset

/-- The generalized Laguerre polynomial of index `n` and real parameter `α`.
Here `Ring.choose u m` is the product of `u - i` for `0 ≤ i < m`, divided by `m!`. -/
@[expose] public def laguerre (α : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), C (Ring.choose (n + α) (n - j) / j.factorial) * (-X) ^ j

/-- The explicit falling-product formula for the generalized Laguerre polynomial, with the
empty product equal to one. It holds for every real parameter `α` and natural index `n`. -/
public theorem laguerre_eq_prod (α : ℝ) (n : ℕ) :
    laguerre α n = ∑ j ∈ range (n + 1),
      C (((∏ i ∈ range (n - j), (n + α - i)) / (n - j).factorial) / j.factorial) * (-X) ^ j := by
  have h (m : ℕ) : (descPochhammer ℤ m).smeval (n + α) = ∏ i ∈ range m, (n + α - i) := by
    induction m with
    | zero => simp [smeval_one]
    | succ m ih =>
      rw [descPochhammer_succ_right, smeval_mul, ih, smeval_sub, smeval_X, smeval_natCast,
        prod_range_succ]
      simp
  unfold laguerre
  refine sum_congr rfl fun j _ => ?_
  rw [Ring.choose_eq_smul, h, smul_eq_mul, inv_mul_eq_div]

private def weight (j : ℕ) : ℝ := (-1 : ℝ) ^ j / j.factorial

private def bin (α : ℝ) (n j : ℕ) : ℝ := Ring.choose (n + α) (n - j)

private theorem laguerre_sum (α : ℝ) (n : ℕ) :
    laguerre α n = ∑ j ∈ range (n + 1), C (bin α n j * weight j) * X ^ j := by
  refine sum_congr rfl fun j _ => ?_
  rw [neg_pow, ← mul_assoc, show (-1 : ℝ[X]) ^ j = C ((-1 : ℝ) ^ j) by simp,
    ← C_mul, div_mul_eq_mul_div, mul_div_assoc]
  rfl

private theorem laguerre_coeff (α : ℝ) (n j : ℕ) :
    (laguerre α n).coeff j = if j ≤ n then bin α n j * weight j else 0 := by
  rw [laguerre_sum, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]

/-- The generalized Laguerre polynomial has degree `n` for every real parameter. -/
public theorem laguerre_degree (α : ℝ) (n : ℕ) : (laguerre α n).degree = n := by
  apply degree_eq_of_le_of_coeff_ne_zero
  · rw [degree_le_iff_coeff_zero]
    intro j hj
    have hj' : n < j := by exact_mod_cast hj
    simp [laguerre_coeff, hj'.not_ge]
  · simp [laguerre_coeff, bin, weight, Nat.factorial_ne_zero]

private def laguerreBasis (α : ℝ) : Module.Basis ℕ ℝ ℝ[X] :=
  let S : Polynomial.Sequence ℝ := ⟨laguerre α, laguerre_degree α⟩
  S.basis (fun i => IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr (S.ne_zero i)))

/-- For `α > -1`, a real-linear endomorphism is Laguerre diagonal with eigenvalue sequence
`l` if it sends each `Lₙ^(α)` to `l n` times that same polynomial. -/
@[expose] public def IsLaguerreDiagonal (α : ℝ) (l : ℕ → ℝ) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) : Prop :=
  -1 < α ∧ ∀ n, T (laguerre α n) = l n • laguerre α n

/-- The real-linear endomorphism of `ℝ[X]` multiplying `Lₙ^(α)` by `l n` for every `n`.
The basis construction works for all real `α`; the multiplier problem takes `α > -1`. -/
public def laguerreDiagonal (α : ℝ) (l : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (laguerreBasis α).constr ℝ (fun n => l n • laguerre α n)

/-- For every real `α` and real sequence `l`, the diagonal operator has the prescribed action
on the generalized Laguerre polynomial of each natural index. -/
public theorem laguerreDiagonal_apply (α : ℝ) (l : ℕ → ℝ) (n : ℕ) :
    laguerreDiagonal α l (laguerre α n) = l n • laguerre α n := by
  simpa only [laguerreDiagonal, laguerreBasis, Polynomial.Sequence.basis_eq_self] using
    (laguerreBasis α).constr_basis ℝ (fun i => l i • laguerre α i) n

/-- For every real `α > -1` and every real sequence `l` there is a unique real-linear
endomorphism of `ℝ[X]` with eigenvalues `l n` on the polynomials `Lₙ^(α)`. -/
public theorem existsUnique_laguerreDiagonal (α : ℝ) (hα : -1 < α) (l : ℕ → ℝ) :
    ∃! T, IsLaguerreDiagonal α l T := by
  refine ⟨laguerreDiagonal α l, ⟨hα, laguerreDiagonal_apply α l⟩, fun T hT => ?_⟩
  apply (laguerreBasis α).ext
  intro i
  simpa only [laguerreBasis, Polynomial.Sequence.basis_eq_self] using
    (hT.2 i).trans (laguerreDiagonal_apply α l i).symm

/-- The negative-exponential symbol of a real-linear polynomial operator `T` is the formal
series whose coefficient at `yⁿ` is `(-1)ⁿ T(Xⁿ) / n!`. -/
@[expose] public def exponentialSymbol (T : ℝ[X] →ₗ[ℝ] ℝ[X]) : PowerSeries ℝ[X] :=
  PowerSeries.mk (fun n => C ((-1 : ℝ) ^ n / n.factorial) * T (X ^ n))

/-- The coefficient at each natural index of the formal symbol of any real-linear
endomorphism of `ℝ[X]`, in the negative-exponential convention. -/
public theorem coeff_exponentialSymbol (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) :
    PowerSeries.coeff n (exponentialSymbol T) = C ((-1 : ℝ) ^ n / n.factorial) * T (X ^ n) :=
  PowerSeries.coeff_mk _ _

/-! ## The inverse change of basis -/

-- The intermediate index k can be eliminated without dividing by any binomial coefficient.
private theorem bin_chain (α : ℝ) {n k j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) :
    bin α n k * bin α k j = ((n - j).choose (k - j) : ℝ) * bin α n j := by
  have h := Ring.choose_smul_choose (n + α) (n := n - j) (k := n - k) (by omega)
  rw [nsmul_eq_mul, show n - j - (n - k) = k - j by omega,
    show (n : ℝ) + α - ↑(n - k) = k + α by rw [Nat.cast_sub hkn]; ring] at h
  have hc : (n - j).choose (n - k) = (n - j).choose (k - j) := by
    rw [← Nat.choose_symm (show k - j ≤ n - j by omega), show n - j - (k - j) = n - k by omega]
  rw [hc] at h
  exact h.symm

private def expansion (α : ℝ) (l : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), ((-1 : ℝ) ^ (n - k) * bin α n k * l k) • laguerre α k

private theorem expansion_coeff (α : ℝ) (l : ℕ → ℝ) (n j : ℕ) :
    (expansion α l n).coeff j = if j ≤ n then
      weight j * bin α n j * (fwdDiff 1)^[n - j] l j else 0 := by
  rw [expansion, finsetSum_coeff]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, laguerre_coeff]
  by_cases hj : j ≤ n
  · rw [ite_eq_left hj, ← sum_range_add_sum_Ico _ (show j ≤ n + 1 by omega),
      sum_eq_zero (s := range j) (by
        intro i hi
        simp [ite_eq_right (mem_range.mp hi).not_ge]), zero_add, sum_Ico_eq_sum_range,
      show n + 1 - j = n - j + 1 by omega, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, smul_eq_mul, mul_one]
    have hki : j + i ≤ n := by simp only [mem_range] at hi; omega
    rw [ite_eq_left (Nat.le_add_right j i), show n - (j + i) = n - j - i by omega]
    have h := bin_chain α (Nat.le_add_right j i) hki
    rw [Nat.add_sub_cancel_left] at h
    calc
      _ = (-1 : ℝ) ^ (n - j - i) * (bin α n (j + i) * bin α (j + i) j) *
          l (j + i) * weight j := by ring
      _ = _ := by rw [h]; ring
  · rw [ite_eq_right hj]
    refine sum_eq_zero fun i hi => ?_
    have hij : ¬ j ≤ i := by simp only [mem_range] at hi; omega
    simp [hij]

private theorem inverse_normalized (α : ℝ) (n : ℕ) :
    weight n • (X : ℝ[X]) ^ n = expansion α (fun _ => 1) n := by
  ext j
  rw [expansion_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_X_pow]
  rcases lt_trichotomy j n with hj | rfl | hj
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hj).ne'
    have hz := Function.iterate_fixed (fwdDiff_const (1 : ℕ) (0 : ℝ)) m
    simp [hj.ne, hj.le, hm, Function.iterate_succ_apply, fwdDiff_const, hz]
  · simp [bin]
  · simp [hj.not_ge, hj.ne']

/-- Inverse change of basis: for every real `α`, the monomial `Xⁿ` is `n!` times the
alternating sum of `Lₖ^(α)` with coefficients `choose (n + α) (n - k)`, for `0 ≤ k ≤ n`. -/
public theorem X_pow_eq_sum_laguerre (α : ℝ) (n : ℕ) :
    (X : ℝ[X]) ^ n = (n.factorial : ℝ) • ∑ k ∈ range (n + 1),
      ((-1 : ℝ) ^ k * Ring.choose (n + α) (n - k)) • laguerre α k := by
  have hw : weight n ≠ 0 := by simp [weight, Nat.factorial_ne_zero]
  rw [← smul_right_inj hw, inverse_normalized α, expansion, smul_smul, Finset.smul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have hsign : (-1 : ℝ) ^ n * (-1) ^ k = (-1) ^ (n - k) := by
    rw [← pow_add, show n + k = n - k + 2 * k by omega, pow_add, pow_mul]
    simp
  rw [smul_smul, weight, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    ← mul_assoc, hsign, mul_one]
  rfl

/-- The action on any monomial, for every real parameter and eigenvalue sequence. -/
public theorem laguerreDiagonal_X_pow (α : ℝ) (l : ℕ → ℝ) (n : ℕ) :
    laguerreDiagonal α l (X ^ n) = (n.factorial : ℝ) • ∑ k ∈ range (n + 1),
      ((-1 : ℝ) ^ k * Ring.choose (n + α) (n - k) * l k) • laguerre α k := by
  rw [X_pow_eq_sum_laguerre α n, map_smul, map_sum]
  simp only [map_smul, laguerreDiagonal_apply, smul_smul]

/-- For every real parameter and real eigenvalue sequence, the diagonal operator acts on a
polynomial by summing the inverse basis change over its nonzero monomial coefficients. -/
public theorem laguerreDiagonal_eq_sum (α : ℝ) (l : ℕ → ℝ) (p : ℝ[X]) :
    laguerreDiagonal α l p = p.sum fun n c => ∑ k ∈ range (n + 1),
      C (c * n.factorial * (-1 : ℝ) ^ k * Ring.choose (n + α) (n - k) * l k) * laguerre α k := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, map_sum]
  rw [Polynomial.sum_def]
  refine sum_congr rfl fun n _ => ?_
  rw [← smul_eq_C_mul, map_smul, laguerreDiagonal_X_pow, smul_smul, Finset.smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_smul, ← smul_eq_C_mul, ← mul_assoc, ← mul_assoc]

private theorem symbol_eq_expansion (α : ℝ) (l : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (exponentialSymbol (laguerreDiagonal α l)) = expansion α l n := by
  rw [coeff_exponentialSymbol, ← smul_eq_C_mul]
  change weight n • laguerreDiagonal α l (X ^ n) = _
  rw [← map_smul, inverse_normalized α, expansion, expansion, map_sum]
  simp only [map_smul, laguerreDiagonal_apply, mul_one, smul_smul]

/-! ## Multiplication by the negative exponential -/

private abbrev Series := PowerSeries ℝ[X]

-- The identity operator has symbol exp(-Xy). Substituting X(1+y) in a polynomial uses
-- ordinary polynomial evaluation, so no power series with nonzero constant term is composed.
private def shifted (α : ℝ) (k : ℕ) : Series :=
  aeval (PowerSeries.C (X : ℝ[X]) * (1 + PowerSeries.X)) (laguerre α k)

private theorem shifted_coeff (α : ℝ) (k t j : ℕ) :
    (PowerSeries.coeff t (shifted α k)).coeff j =
      (laguerre α k).coeff j * (j.choose t : ℝ) := by
  rw [shifted, laguerre_sum, map_sum, map_sum, finsetSum_coeff]
  have hterm (i : ℕ) (c : ℝ) :
      PowerSeries.coeff t (aeval (PowerSeries.C (X : ℝ[X]) * (1 + PowerSeries.X))
        (C c * X ^ i) : Series) = C (c * (i.choose t : ℝ)) * X ^ i := by
    rw [map_mul, aeval_C, map_pow, aeval_X, mul_pow, PowerSeries.algebraMap_apply,
      ← Polynomial.C_eq_algebraMap, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, ← Polynomial.coe_X, ← Polynomial.coe_one, ← Polynomial.coe_add,
      ← Polynomial.coe_pow, Polynomial.coeff_coe, coeff_one_add_X_pow, map_mul, C_eq_natCast]
    ring
  simp only [hterm, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]
  split <;> simp

private theorem weight_mul {j r : ℕ} (h : r ≤ j) :
    weight r * weight (j - r) = weight j * (j.choose r : ℝ) := by
  have hfac : (j.choose r : ℝ) * r.factorial * (j - r).factorial = j.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have h1 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((j - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  unfold weight
  rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le h]
  field_simp
  rw [← hfac]
  ring

private theorem mixed_term (α : ℝ) (k s j t : ℕ) :
    (PowerSeries.coeff t (shifted α k) *
      PowerSeries.coeff (s - t) (exponentialSymbol LinearMap.id)).coeff j =
    if s - t ≤ j then
      weight (s - t) * ((laguerre α k).coeff (j - (s - t)) *
        ((j - (s - t)).choose t : ℝ)) else 0 := by
  rw [coeff_exponentialSymbol, LinearMap.id_apply, mul_comm, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', shifted_coeff]
  split <;> simp [weight]

-- At x^j y^s the t-th term uses x^(j-s+t) from the Laguerre polynomial. Its two
-- factorials combine to give choose(j,s-t), and selecting t more factors gives choose(s,t).
private theorem mixed_term_eq (α : ℝ) {k s j t : ℕ} (ht : t ≤ s) (hs : s ≤ j) :
    (PowerSeries.coeff t (shifted α k) *
      PowerSeries.coeff (s - t) (exponentialSymbol LinearMap.id)).coeff j =
    if t ≤ k + s - j ∧ j ≤ k + s then
      weight j * (j.choose s : ℝ) * ((s.choose t : ℝ) * Ring.choose (k + α) (k + s - j - t))
    else 0 := by
  rw [mixed_term, ite_eq_left (show s - t ≤ j by omega), laguerre_coeff]
  by_cases h : j - (s - t) ≤ k
  · rw [ite_eq_left h, ite_eq_left (show t ≤ k + s - j ∧ j ≤ k + s by omega), bin,
      show k - (j - (s - t)) = k + s - j - t by omega]
    have hc : (j.choose (s - t) : ℝ) * (j - (s - t)).choose t =
        (j.choose s : ℝ) * s.choose t := by
      have hv := Nat.choose_mul (n := j) (k := s) (s := s - t) (by omega)
      rw [Nat.choose_symm ht, show s - (s - t) = t by omega] at hv
      exact_mod_cast hv.symm
    have hw := weight_mul (show s - t ≤ j by omega)
    calc
      _ = weight (s - t) * weight (j - (s - t)) *
          ((j - (s - t)).choose t : ℝ) * Ring.choose (k + α) (k + s - j - t) := by ring
      _ = _ := by rw [hw, mul_assoc (weight j), hc]; ring
  · rw [ite_eq_right h, ite_eq_right (show ¬(t ≤ k + s - j ∧ j ≤ k + s) by omega)]
    simp

private theorem mixed_term_zero (α : ℝ) {k s j t : ℕ} (h : j < s) :
    (PowerSeries.coeff t (shifted α k) *
      PowerSeries.coeff (s - t) (exponentialSymbol LinearMap.id)).coeff j = 0 := by
  rw [mixed_term]
  split
  · rw [Nat.choose_eq_zero_of_lt (show j - (s - t) < t by omega)]
    simp
  · rfl

private theorem vandermonde (u : ℝ) (s d : ℕ) :
    (∑ t ∈ range (s + 1), if t ≤ d then
      (s.choose t : ℝ) * Ring.choose u (d - t) else 0) = Ring.choose (s + u) d := by
  rw [Ring.add_choose_eq d (Commute.all (s : ℝ) u),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Ring.choose_natCast]
  let g (t : ℕ) := (s.choose t : ℝ) * Ring.choose u (d - t)
  trans ∑ t ∈ range (d + 1), if t ≤ d then g t else 0
  · rcases le_total s d with h | h
    · refine sum_subset (range_mono (by omega)) fun t _ ht => ?_
      have hst : s < t := by simp only [mem_range] at ht; omega
      simp [Nat.choose_eq_zero_of_lt hst]
    · symm
      refine sum_subset (range_mono (by omega)) fun t _ ht => ?_
      rw [ite_eq_right (by simp only [mem_range] at ht; omega)]
  · exact sum_congr rfl fun t ht => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp ht))

-- Extract x^j y^s from exp(-Xy) Lₖ(X(1+y)). In the nonzero range the dependence on k
-- and s in the generalized binomial combines into k+s.
private theorem mixed_coeff (α : ℝ) (k s j : ℕ) :
    (PowerSeries.coeff s (shifted α k * exponentialSymbol LinearMap.id)).coeff j =
      if j ≤ k + s then weight j * bin α (k + s) j * j.choose s else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, finsetSum_coeff]
  by_cases hs : s ≤ j
  · have hterm (t : ℕ) (ht : t ∈ range (s + 1)) :=
      mixed_term_eq α (k := k) (Nat.le_of_lt_succ (mem_range.mp ht)) hs
    rw [sum_congr rfl hterm]
    by_cases hj : j ≤ k + s
    · rw [ite_eq_left hj, bin, Nat.cast_add, show (k : ℝ) + s + α = s + (k + α) by ring,
        ← vandermonde]
      rw [mul_right_comm, Finset.mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp only [hj, and_true, mul_ite, mul_zero]
    · simp [hj]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hs), Nat.cast_zero, mul_zero, ite_self]
    exact sum_eq_zero fun _ _ => mixed_term_zero α (lt_of_not_ge hs)

-- In a sum of yᵏ Fₖ(y), only k ≤ n contributes to degree n.
private def seriesSum (a : ℕ → ℝ) (F : ℕ → Series) : Series :=
  PowerSeries.mk fun n => ∑ k ∈ range (n + 1), C (a k) * PowerSeries.coeff (n - k) (F k)

private theorem seriesSum_mul (a : ℕ → ℝ) (F : ℕ → Series) (P : Series) (n : ℕ) :
    PowerSeries.coeff n (seriesSum a F * P) =
      ∑ k ∈ range (n + 1), C (a k) * PowerSeries.coeff (n - k) (F k * P) := by
  let g (k i : ℕ) := C (a k) * PowerSeries.coeff (i - k) (F k) * PowerSeries.coeff (n - i) P
  have hswap := sum_Ico_Ico_comm 0 (n + 1) g
  simp only [Nat.Ico_zero_eq_range] at hswap
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [seriesSum, PowerSeries.coeff_mk, Finset.sum_mul]
  change (∑ i ∈ range (n + 1), ∑ k ∈ range (i + 1), g k i) = _
  rw [← hswap]
  refine sum_congr rfl fun k hk => ?_
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [g, Nat.add_sub_cancel_left, Nat.sub_add_eq, mul_assoc]

private theorem shift_difference (l : ℕ → ℝ) {j n : ℕ} (hj : j ≤ n) :
    (fwdDiff 1)^[n - j] l j =
      ∑ s ∈ range (n + 1), (j.choose s : ℝ) * (fwdDiff 1)^[n - s] l 0 := by
  let u := (fwdDiff 1)^[n - j] l
  have h := (MetaMathlibExt.binomial_inversion_iff u
    (fun i => (fwdDiff 1)^[i] u 0)).mpr (fun i => by
      simp [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul]) j
  change u j = _
  rw [h]
  unfold u
  trans ∑ s ∈ range (j + 1), (j.choose s : ℝ) * (fwdDiff 1)^[n - s] l 0
  · rw [← sum_range_reflect (fun s => (j.choose s : ℝ) * (fwdDiff 1)^[n - s] l 0)]
    refine sum_congr rfl fun s hs => ?_
    have hsj := Nat.le_of_lt_succ (mem_range.mp hs)
    rw [Nat.add_sub_cancel, Nat.choose_symm hsj, show n - (j - s) = s + (n - j) by omega,
      Function.iterate_add_apply]
  · refine sum_subset (range_mono (by omega)) fun s _ hs => ?_
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hs; omega), Nat.cast_zero, zero_mul]

/-- **Shifted Laguerre expansion of the symbol.** Let `α > -1` be real and `l` any real
sequence. With `a k` its `k`th forward difference at zero, the symbol of the Laguerre diagonal
operator is `exp(-Xy) ∑ₖ aₖ yᵏ Lₖ^(α)(X(1+y))`. The exponential is the symbol of the identity.
The formal sum is specified by its coefficient at `n`, to which only `k ≤ n` contributes.
The parameter restriction gives the usual Laguerre setting; the identity itself is formal
and does not require it. -/
public theorem laguerre_symbol_expansion (α : ℝ) (_hα : -1 < α) (l : ℕ → ℝ) :
    let a := fun k : ℕ => ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * k.choose j * l j
    let z := PowerSeries.C (X : ℝ[X]) * (1 + PowerSeries.X)
    exponentialSymbol (laguerreDiagonal α l) = exponentialSymbol LinearMap.id *
      PowerSeries.mk (fun n => ∑ k ∈ range (n + 1),
        C (a k) * PowerSeries.coeff (n - k) (aeval z (laguerre α k))) := by
  intro a z
  have ha (k : ℕ) : a k = (fwdDiff 1)^[k] l 0 := by
    simp [a, fwdDiff_iter_eq_sum_shift, zsmul_eq_mul]
  change exponentialSymbol (laguerreDiagonal α l) =
    exponentialSymbol LinearMap.id * seriesSum a (shifted α)
  rw [mul_comm]
  apply PowerSeries.ext
  intro n
  rw [symbol_eq_expansion, seriesSum_mul]
  ext j
  rw [expansion_coeff, finsetSum_coeff, ← sum_range_reflect]
  simp only [Nat.add_sub_cancel, coeff_C_mul, mixed_coeff]
  by_cases hj : j ≤ n
  · rw [ite_eq_left hj, shift_difference l hj, Finset.mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hsn := Nat.le_of_lt_succ (mem_range.mp hs)
    rw [show n - (n - s) = s by omega, Nat.sub_add_cancel hsn, ite_eq_left hj, ha]
    ring
  · rw [ite_eq_right hj]
    symm
    refine sum_eq_zero fun s hs => ?_
    rw [Nat.add_sub_of_le (Nat.sub_le n s), ite_eq_right hj, mul_zero]

end MathlibExt
