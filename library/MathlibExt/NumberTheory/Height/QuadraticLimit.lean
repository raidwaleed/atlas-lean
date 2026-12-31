/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# The quadratic limit of a function with an approximate parallelogram law

Let `G` be a commutative group and `h` a real function on `G` such that `h (P + Q) + h (P - Q)` and
`2 * h P + 2 * h Q` differ by at most a constant `C`, for all `P` and `Q` in `G`. For example, the
heights of the rational points of an abelian variety which are given by finitely many global
sections of a symmetric line bundle without a common zero have this property.

* `quadraticLimit h P` is the limit of `h (2 ^ n • P) / 4 ^ n`, and the sequence converges
  (`tendsto_quadraticLimit`).
* `quadraticLimit_add_add_quadraticLimit_sub`, `quadraticLimit_zsmul`: the limit satisfies the
  parallelogram law exactly, and its value at `m • P` is `m ^ 2` times its value at `P`, for every
  integer `m`.
* `abs_sub_quadraticLimit_le`: the limit differs from `h` by at most `C / 2`.
* `quadraticLimit_nonneg`: the limit is nonnegative if `h` is nonnegative at every point.
* `quadraticLimit_eq_zero_iff`: if `h` is bounded only on finite sets, the limit is zero exactly at
  the elements of finite order.

The construction is Tate's, for the Néron–Tate height on an abelian variety. The case `P = Q` of the
hypothesis says that `h (2 • P)` and `4 * h P` differ by a bounded amount. So two consecutive terms
of the sequence differ by at most a constant times `(1 / 4) ^ n`, and the sequence converges. For
the last statement, if the limit is zero at `P`, it is zero at all multiples of `P`. So `h` is
bounded on the multiples of `P`, and there are only finitely many of them.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.NumberTheory.Height

variable {G : Type*} [AddCommGroup G] {h f : G → ℝ} {C : ℝ}

/-! ### Functions with the parallelogram law -/

private theorem zero_of_parallelogram (hf : ∀ P Q, f (P + Q) + f (P - Q) = 2 * f P + 2 * f Q) :
    f 0 = 0 := by
  have h := hf 0 0
  rw [add_zero, sub_zero] at h
  linarith

private theorem nsmul_of_parallelogram (hf : ∀ P Q, f (P + Q) + f (P - Q) = 2 * f P + 2 * f Q)
    (P : G) (n : ℕ) : f (n • P) = (n : ℝ) ^ 2 * f P := by
  induction n using Nat.twoStepInduction with
  | zero => rw [zero_smul, zero_of_parallelogram hf]; norm_num
  | one => rw [one_smul]; norm_num
  | more n h₁ h₂ =>
    have h := hf ((n + 1) • P) P
    rw [show (n + 1) • P + P = (n + 2) • P by rw [← succ_nsmul],
      show (n + 1) • P - P = n • P by rw [succ_nsmul, add_sub_cancel_right], h₁, h₂] at h
    push_cast at h ⊢
    linarith

/-- **Functions with the parallelogram law are quadratic.** Let `f` be a real function on a
commutative group such that `f (P + Q) + f (P - Q) = 2 * f P + 2 * f Q` for all `P` and `Q`. Then
`f (m • P) = m ^ 2 * f P` for every integer `m`. -/
theorem map_zsmul_of_parallelogram (hf : ∀ P Q, f (P + Q) + f (P - Q) = 2 * f P + 2 * f Q)
    (m : ℤ) (P : G) : f (m • P) = (m : ℝ) ^ 2 * f P := by
  have neg (Q : G) : f (-Q) = f Q := by
    have h := hf 0 Q
    rw [zero_add, zero_sub, zero_of_parallelogram hf] at h
    linarith
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [natCast_zsmul, nsmul_of_parallelogram hf, Int.cast_natCast]
  · rw [neg_smul, neg, natCast_zsmul, nsmul_of_parallelogram hf]
    push_cast
    ring

/-! ### The limit -/

/-- **The quadratic limit.** Let `h` be a real function on a commutative group. This is the function
whose value at `P` is the limit of `h (2 ^ n • P) / 4 ^ n` for `n` going to infinity. The value has
no meaning if the sequence does not converge; it converges if `h` satisfies the parallelogram law up
to a bounded amount (`tendsto_quadraticLimit`). -/
noncomputable def quadraticLimit (h : G → ℝ) (P : G) : ℝ :=
  limUnder atTop fun n : ℕ ↦ h (2 ^ n • P) / 4 ^ n

variable (hC : ∀ P Q, |h (P + Q) + h (P - Q) - (2 * h P + 2 * h Q)| ≤ C)
include hC

private theorem dist_le (P : G) (n : ℕ) :
    dist (h (2 ^ n • P) / 4 ^ n) (h (2 ^ (n + 1) • P) / 4 ^ (n + 1)) ≤ 3 * C / 8 * (1 / 4) ^ n := by
  have h₀ := hC 0 0
  have h₁ := hC (2 ^ n • P) (2 ^ n • P)
  rw [add_zero, sub_zero] at h₀
  rw [sub_self, ← two_nsmul, ← mul_nsmul', ← pow_succ'] at h₁
  have h₂ : |h (2 ^ (n + 1) • P) - 4 * h (2 ^ n • P)| ≤ 3 * C / 2 := by
    rw [abs_le] at h₀ h₁ ⊢
    constructor <;> linarith
  have h₃ : (0 : ℝ) < 4 ^ n := by positivity
  rw [Real.dist_eq, abs_sub_comm, show h (2 ^ (n + 1) • P) / 4 ^ (n + 1) - h (2 ^ n • P) / 4 ^ n =
    (h (2 ^ (n + 1) • P) - 4 * h (2 ^ n • P)) / (4 * 4 ^ n) by rw [pow_succ' (4 : ℝ)]; field_simp,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * 4 ^ n), one_div, inv_pow,
    div_le_iff₀ (by positivity)]
  refine h₂.trans_eq ?_
  field_simp
  ring

/-- **Convergence to the quadratic limit.** Let `h` be a real function on a commutative group such
that `h (P + Q) + h (P - Q)` and `2 * h P + 2 * h Q` differ by at most `C` for all `P` and `Q`. Then
the sequence `h (2 ^ n • P) / 4 ^ n` converges to `quadraticLimit h P`, for every `P`. -/
theorem tendsto_quadraticLimit (P : G) :
    Tendsto (fun n : ℕ ↦ h (2 ^ n • P) / 4 ^ n) atTop (𝓝 (quadraticLimit h P)) :=
  (cauchySeq_of_le_geometric (1 / 4) (3 * C / 8) (by norm_num) (dist_le hC P)).tendsto_limUnder

/-- Let `h` be a real function on a commutative group such that `h (P + Q) + h (P - Q)` and
`2 * h P + 2 * h Q` differ by at most `C` for all `P` and `Q`. Then `h` differs from its quadratic
limit (`quadraticLimit`) by at most `C / 2`. -/
theorem abs_sub_quadraticLimit_le (P : G) : |h P - quadraticLimit h P| ≤ C / 2 := by
  have h₁ := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (3 * C / 8) (by norm_num) (dist_le hC P)
    (tendsto_quadraticLimit hC P)
  rw [pow_zero, pow_zero, one_smul, div_one, Real.dist_eq] at h₁
  exact h₁.trans_eq (by ring)

/-- **The parallelogram law for the quadratic limit.** Let `h` be a real function on a commutative
group such that `h (P + Q) + h (P - Q)` and `2 * h P + 2 * h Q` differ by at most `C` for all `P`
and `Q`. Then its quadratic limit (`quadraticLimit`) satisfies the parallelogram law exactly. -/
theorem quadraticLimit_add_add_quadraticLimit_sub (P Q : G) :
    quadraticLimit h (P + Q) + quadraticLimit h (P - Q) =
      2 * quadraticLimit h P + 2 * quadraticLimit h Q := by
  have T := tendsto_quadraticLimit hC
  have h₁ := ((T (P + Q)).add (T (P - Q))).sub (((T P).const_mul 2).add ((T Q).const_mul 2))
  refine sub_eq_zero.1 (tendsto_nhds_unique h₁ (squeeze_zero_norm (a := fun n ↦ C * (1 / 4) ^ n)
    (fun n ↦ ?_) ?_))
  · have h₂ := hC (2 ^ n • P) (2 ^ n • Q)
    rw [← smul_add, ← smul_sub] at h₂
    have h₃ : (0 : ℝ) < 4 ^ n := by positivity
    rw [Real.norm_eq_abs, show h (2 ^ n • (P + Q)) / 4 ^ n + h (2 ^ n • (P - Q)) / 4 ^ n -
      (2 * (h (2 ^ n • P) / 4 ^ n) + 2 * (h (2 ^ n • Q) / 4 ^ n)) =
        (h (2 ^ n • (P + Q)) + h (2 ^ n • (P - Q)) - (2 * h (2 ^ n • P) + 2 * h (2 ^ n • Q))) /
          4 ^ n by ring, abs_div, abs_of_pos h₃, one_div, inv_pow, ← div_eq_mul_inv]
    gcongr
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).const_mul C

/-- Let `h` be a real function on a commutative group such that `h (P + Q) + h (P - Q)` and
`2 * h P + 2 * h Q` differ by at most `C` for all `P` and `Q`. The value of its quadratic limit
(`quadraticLimit`) at `m • P` is `m ^ 2` times the value at `P`, for every integer `m`. -/
theorem quadraticLimit_zsmul (m : ℤ) (P : G) :
    quadraticLimit h (m • P) = (m : ℝ) ^ 2 * quadraticLimit h P :=
  map_zsmul_of_parallelogram (quadraticLimit_add_add_quadraticLimit_sub hC) m P

/-- Let `h` be a real function on a commutative group such that `h (P + Q) + h (P - Q)` and
`2 * h P + 2 * h Q` differ by at most `C` for all `P` and `Q`. If `h P ≥ 0` for all `P`, its
quadratic limit (`quadraticLimit`) is nonnegative at every point. -/
theorem quadraticLimit_nonneg (h₀ : ∀ P, 0 ≤ h P) (P : G) : 0 ≤ quadraticLimit h P :=
  ge_of_tendsto' (tendsto_quadraticLimit hC P) fun _ ↦ div_nonneg (h₀ _) (by positivity)

/-- **The zeros of the quadratic limit.** Let `h` be a real function on a commutative group such
that `h (P + Q) + h (P - Q)` and `2 * h P + 2 * h Q` differ by at most `C` for all `P` and `Q`, and
such that for every real number `B` there are only finitely many `P` with `h P ≤ B`. The quadratic
limit of `h` (`quadraticLimit`) is zero at `P` if and only if `P` has finite order. -/
theorem quadraticLimit_eq_zero_iff (hfin : ∀ B : ℝ, {P | h P ≤ B}.Finite) {P : G} :
    quadraticLimit h P = 0 ↔ IsOfFinAddOrder P := by
  constructor
  · intro h₀
    by_contra hP
    refine Set.infinite_range_of_injective (injective_nsmul_iff_not_isOfFinAddOrder.2 hP)
      ((hfin (C / 2)).subset ?_)
    rintro _ ⟨n, rfl⟩
    have h₁ := quadraticLimit_zsmul hC n P
    rw [h₀, mul_zero, natCast_zsmul] at h₁
    have h₂ := abs_sub_quadraticLimit_le hC (n • P)
    rw [h₁, sub_zero] at h₂
    exact (le_abs_self _).trans h₂
  · intro hP
    obtain ⟨n, hn, h₁⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hP
    have h₂ := quadraticLimit_zsmul hC n P
    rw [natCast_zsmul, h₁,
      zero_of_parallelogram (quadraticLimit_add_add_quadraticLimit_sub hC)] at h₂
    exact (mul_eq_zero.1 h₂.symm).resolve_left (pow_ne_zero 2 (by exact_mod_cast hn.ne'))

end MathlibExt.NumberTheory.Height
