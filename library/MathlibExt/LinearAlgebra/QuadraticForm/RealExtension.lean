/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
import Mathlib.Tactic

/-!
# Quadratic forms on the real vector space of a commutative group

Let `G` be a commutative group, written additively, and `ℝ ⊗ G` its tensor product with the real
numbers over the integers, a real vector space.

* `QuadraticForm.existsUnique_tmul_eq`: a real function `q` on `G` with the parallelogram law
  `q (x + y) + q (x - y) = 2 * q x + 2 * q y` extends to exactly one quadratic form on `ℝ ⊗ G`.
* `QuadraticForm.eq_of_forall_abs_sub_le`: two quadratic forms on `ℝ ⊗ G` are equal if their values
  at the elements of `G` differ by a bounded amount.
* `QuadraticForm.posDef_of_forall_finite`: a quadratic form `Q` on `ℝ ⊗ G` is positive definite if,
  for every real number `B`, there are only finitely many elements `x` of `G` with `Q (1 ⊗ x) ≤ B`.
  If it is only known that `Q (1 ⊗ x) > 0` for all `x ≠ 0`, then `Q` can have zeros in `ℝ ⊗ G`.
* `QuadraticForm.apply_one_tmul_eq_zero_iff`: under the same hypothesis, `Q (1 ⊗ x) = 0` if and only
  if `x` has finite order.

The group does not have to be finitely generated. For example, it can be the group of the rational
points of an abelian variety over a number field, with a canonical height as the function `q`.

## Proof

The parallelogram law implies that
`q (x + y + z) + q x + q y + q z = q (x + y) + q (x + z) + q (y + z)`. So
`(q (x + y) - q x - q y) / 2` is additive in `x` and in `y`, and it extends to a bilinear form on
`ℝ ⊗ G`.

For the third statement, note first that `Q (1 ⊗ x)` is not negative. Otherwise all the multiples of
`x` would be different and in the set of the elements with nonpositive values. Let `v` be the sum of
finitely many elements `a i ⊗ g i` of `ℝ ⊗ G`. For a natural number `m`, let `x m` be the sum of the
elements `⌊m * a i⌋ • g i` of `G`. The vector `r m = m • v - 1 ⊗ x m` is a combination of the
vectors `1 ⊗ g i` with coefficients between `0` and `1`. So every linear form and `Q` are bounded on
the set of all the `r m`. Since `Q (1 ⊗ x m)` is not negative, it follows for large `m` that `Q v`
is not negative. So `Q` is nonnegative. Suppose now that `Q v = 0`. Then `v` is orthogonal to all
vectors for the polar form of `Q`, and `Q (1 ⊗ x m) = Q (r m)` is bounded. So the `x m` are in a
finite set, and every linear form is bounded on the set of all the `m • v`. Therefore `v = 0`.
-/

@[expose] public section

open TensorProduct

namespace QuadraticForm

variable {G : Type*} [AddCommGroup G]

/-! ### The extension of a function with the parallelogram law -/

section Extension

variable {q : G → ℝ} (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
include hq

private theorem map_zero_of_parallelogram : q 0 = 0 := by
  have h := hq 0 0
  rw [add_zero, sub_zero] at h
  linarith

-- The third cross effect of a function with the parallelogram law is zero.
private theorem map_add_add_of_parallelogram (x y z : G) :
    q (x + y + z) + (q x + q y + q z) = q (x + y) + q (x + z) + q (y + z) := by
  have h₁ := hq (x + y) z
  have h₂ := hq (x + z) y
  have h₃ := hq x (y - z)
  have h₄ := hq y z
  rw [show x + z + y = x + y + z by abel] at h₂
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x + z - y by abel] at h₃
  linarith

-- The symmetric bilinear form of a function with the parallelogram law.
private noncomputable def bilin : G →ₗ[ℤ] G →ₗ[ℤ] ℝ :=
  AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun x ↦ AddMonoidHom.toIntLinearMap
    (AddMonoidHom.mk' (fun y ↦ (q (x + y) - q x - q y) / 2) fun y z ↦ by
      have h := map_add_add_of_parallelogram hq x y z
      rw [add_assoc] at h
      linarith)) fun x y ↦ LinearMap.ext fun z ↦ by
        have h := map_add_add_of_parallelogram hq x y z
        change (q (x + y + z) - q (x + y) - q z) / 2 =
          (q (x + z) - q x - q z) / 2 + (q (y + z) - q y - q z) / 2
        linarith)

/-- **Functions with the parallelogram law are quadratic forms.** Let `G` be a commutative group and
`q` a real function on `G` such that `q (x + y) + q (x - y) = 2 * q x + 2 * q y` for all `x` and
`y`. There is exactly one quadratic form on the real vector space `ℝ ⊗ G` whose value at `1 ⊗ x` is
`q x` for every `x` in `G`. -/
theorem existsUnique_tmul_eq :
    ∃! Q : QuadraticForm ℝ (ℝ ⊗[ℤ] G), ∀ x, Q (1 ⊗ₜ x) = q x := by
  let B : LinearMap.BilinForm ℝ (ℝ ⊗[ℤ] G) := LinearMap.liftBaseChange ℝ
    ((LinearMap.liftBaseChangeEquiv ℝ).toLinearMap.restrictScalars ℤ ∘ₗ bilin hq)
  have hB (x : G) : B.toQuadraticMap (1 ⊗ₜ x) = q x := by
    have h₁ : B.toQuadraticMap (1 ⊗ₜ x) = 1 * (1 * ((q (x + x) - q x - q x) / 2)) := rfl
    have h₂ := hq x x
    rw [sub_self, map_zero_of_parallelogram hq] at h₂
    rw [h₁]
    linarith
  exact ⟨B.toQuadraticMap, hB, fun Q hQ ↦ baseChange_ext fun x ↦ (hQ x).trans (hB x).symm⟩

end Extension

/-! ### Positive definite extensions -/

-- The values of a quadratic form at the multiples of an element of the group.
private theorem apply_one_tmul_nsmul (Q : QuadraticForm ℝ (ℝ ⊗[ℤ] G)) (n : ℕ) (x : G) :
    Q (1 ⊗ₜ (n • x)) = n * n * Q (1 ⊗ₜ x) := by
  rw [TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul ℝ, QuadraticMap.map_smul, smul_eq_mul]

/-- **Quadratic forms which differ by a bounded amount on a group are equal.** Let `G` be a
commutative group and let `Q` and `Q'` be two quadratic forms on the real vector space `ℝ ⊗ G`. If
the values of `Q` and `Q'` at the elements `1 ⊗ x` for `x` in `G` differ by at most a constant, then
`Q = Q'`. -/
theorem eq_of_forall_abs_sub_le {Q Q' : QuadraticForm ℝ (ℝ ⊗[ℤ] G)} {C : ℝ}
    (h : ∀ x : G, |Q (1 ⊗ₜ x) - Q' (1 ⊗ₜ x)| ≤ C) : Q = Q' := by
  have h₁ (x : G) : Q (1 ⊗ₜ x) = Q' (1 ⊗ₜ x) := by
    by_contra hne
    have h₂ : 0 < |Q (1 ⊗ₜ x) - Q' (1 ⊗ₜ x)| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (C / |Q (1 ⊗ₜ x) - Q' (1 ⊗ₜ x)|)
    rw [div_lt_iff₀ h₂] at hn
    have h₃ := h (n • x)
    rw [apply_one_tmul_nsmul, apply_one_tmul_nsmul, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ n * n)] at h₃
    have h₄ : (n : ℝ) ≤ n * n := by exact_mod_cast Nat.le_mul_self n
    exact absurd (h₃.trans_lt hn) (not_lt.2 (mul_le_mul_of_nonneg_right h₄ h₂.le))
  exact baseChange_ext h₁

-- An element at which the value is not positive has finite order, because its multiples are in a
-- finite set.
private theorem isOfFinAddOrder_of_le_zero {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] G)}
    (hQ : ∀ B : ℝ, {x : G | Q (1 ⊗ₜ x) ≤ B}.Finite) {x : G} (hx : Q (1 ⊗ₜ x) ≤ 0) :
    IsOfFinAddOrder x := by
  rw [← not_not (a := IsOfFinAddOrder x), ← injective_nsmul_iff_not_isOfFinAddOrder]
  refine fun h ↦ Set.infinite_range_of_injective h ((hQ 0).subset ?_)
  rintro _ ⟨n, rfl⟩
  exact (apply_one_tmul_nsmul Q n x).trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx)

/-- **The zeros of a quadratic form on a group.** Let `G` be a commutative group and `Q` a quadratic
form on the real vector space `ℝ ⊗ G`. Suppose that, for every real number `B`, there are only
finitely many elements `x` of `G` with `Q (1 ⊗ x) ≤ B`. Then `Q (1 ⊗ x) = 0` if and only if `x` has
finite order, for every `x` in `G`. -/
theorem apply_one_tmul_eq_zero_iff {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] G)}
    (hQ : ∀ B : ℝ, {x : G | Q (1 ⊗ₜ x) ≤ B}.Finite) {x : G} :
    Q (1 ⊗ₜ x) = 0 ↔ IsOfFinAddOrder x := by
  refine ⟨fun h ↦ isOfFinAddOrder_of_le_zero hQ h.le, fun h ↦ ?_⟩
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
  have h₁ := apply_one_tmul_nsmul Q n x
  rw [hnx, TensorProduct.tmul_zero, map_zero] at h₁
  have h₂ : (0 : ℝ) < n * n := by positivity
  exact (mul_eq_zero.1 h₁.symm).resolve_left h₂.ne'

/-- **A quadratic form which is bounded only at finitely many points of a group is positive
definite.** Let `G` be a commutative group and `Q` a quadratic form on the real vector space
`ℝ ⊗ G`. Suppose that, for every real number `B`, there are only finitely many elements `x` of `G`
with `Q (1 ⊗ x) ≤ B`. Then `Q` is positive definite. -/
theorem posDef_of_forall_finite {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] G)}
    (hQ : ∀ B : ℝ, {x : G | Q (1 ⊗ₜ x) ≤ B}.Finite) : Q.PosDef := by
  have hsmul (a : ℝ) (v : ℝ ⊗[ℤ] G) : Q (a • v) = a * a * Q v := QuadraticMap.map_smul Q a v
  -- the form is nonnegative on the group
  have h₀ (x : G) : 0 ≤ Q (1 ⊗ₜ x) := by
    by_contra! h
    have hx : IsOfFinAddOrder x := isOfFinAddOrder_of_le_zero hQ h.le
    exact h.ne ((apply_one_tmul_eq_zero_iff hQ).2 hx)
  -- every vector is a combination of finitely many elements of the group, and its multiples are
  -- close to the group
  have key (v : ℝ ⊗[ℤ] G) : ∃ (x : ℕ → G) (r : ℕ → ℝ ⊗[ℤ] G),
      (∀ m : ℕ, (m : ℝ) • v = 1 ⊗ₜ x m + r m) ∧
      (∀ ℓ : Module.Dual ℝ (ℝ ⊗[ℤ] G), ∃ C, ∀ m, |ℓ (r m)| ≤ C) ∧ ∃ C, ∀ m, Q (r m) ≤ C := by
    obtain ⟨S, rfl⟩ := TensorProduct.exists_finset v
    let r (m : ℕ) : ℝ ⊗[ℤ] G := ∑ p ∈ S, Int.fract (m * p.1) • 1 ⊗ₜ p.2
    have hr (ℓ : Module.Dual ℝ (ℝ ⊗[ℤ] G)) (m : ℕ) : |ℓ (r m)| ≤ ∑ p ∈ S, |ℓ (1 ⊗ₜ p.2)| := by
      rw [map_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
    refine ⟨fun m ↦ ∑ p ∈ S, ⌊m * p.1⌋ • p.2, r, fun m ↦ ?_, fun ℓ ↦ ⟨_, hr ℓ⟩,
      ∑ p ∈ S, ∑ p' ∈ S, |QuadraticMap.polar Q (1 ⊗ₜ p.2) (1 ⊗ₜ p'.2)|, fun m ↦ ?_⟩
    · rw [Finset.smul_sum, TensorProduct.tmul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℝ, ← add_smul, Int.floor_add_fract,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one]
    · have h₁ : 2 * Q (r m) = Q.polarBilin (r m) (r m) := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, two_mul]
      have h₂ : |Q.polarBilin (r m) (r m)| ≤
          ∑ p ∈ S, ∑ p' ∈ S, |QuadraticMap.polar Q (1 ⊗ₜ p.2) (1 ⊗ₜ p'.2)| := by
        refine (hr (Q.polarBilin (r m)) m).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
        exact hr (Q.polarBilin (1 ⊗ₜ p.2)) m
      have h₃ := le_abs_self (Q.polarBilin (r m) (r m))
      have h₄ := abs_nonneg (Q.polarBilin (r m) (r m))
      linarith
  -- the values at the elements of the group which are close to the multiples of a vector
  have hval (v : ℝ ⊗[ℤ] G) (x : ℕ → G) (r : ℕ → ℝ ⊗[ℤ] G)
      (h : ∀ m : ℕ, (m : ℝ) • v = 1 ⊗ₜ x m + r m) (m : ℕ) :
      Q (1 ⊗ₜ x m) = m * m * Q v + Q (r m) - m * Q.polarBilin v (r m) := by
    have h₁ : (1 : ℝ) ⊗ₜ[ℤ] x m = (m : ℝ) • v + (-1 : ℝ) • r m := by
      rw [h m]
      module
    have h₂ : QuadraticMap.polar Q ((m : ℝ) • v) ((-1 : ℝ) • r m) =
        -(m * Q.polarBilin v (r m)) := by
      rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
        QuadraticMap.polarBilin_apply_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [h₁, QuadraticMap.map_add Q, hsmul, hsmul, h₂]
    ring
  -- the form is nonnegative
  have h₁ (v : ℝ ⊗[ℤ] G) : 0 ≤ Q v := by
    obtain ⟨x, r, h, hℓ, C, hC⟩ := key v
    obtain ⟨D, hD⟩ := hℓ (Q.polarBilin v)
    by_contra! hv
    have hC₀ : 0 ≤ |C| := abs_nonneg C
    have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
    obtain ⟨m, hm⟩ := exists_nat_gt ((|C| + D + 1) / -Q v)
    rw [div_lt_iff₀ (neg_pos.2 hv)] at hm
    have hm₁ : (1 : ℝ) ≤ m := by
      have h₂ : (m : ℝ) ≠ 0 := by
        rintro h₃
        rw [h₃, zero_mul] at hm
        linarith
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h₂)
    have h₂ := h₀ (x m)
    rw [hval v x r h m] at h₂
    have h₃ := (hC m).trans (le_abs_self C)
    have h₄ := (abs_le.1 (hD m)).1
    nlinarith
  -- a vector with the value zero is orthogonal to all vectors
  have h₂ (v : ℝ ⊗[ℤ] G) (hv : Q v = 0) (w : ℝ ⊗[ℤ] G) : Q.polarBilin v w = 0 := by
    by_contra hvw
    have h₃ := h₁ ((-(Q w + 1) / Q.polarBilin v w) • v + w)
    rw [QuadraticMap.map_add Q, hsmul, hv, mul_zero, zero_add, QuadraticMap.polar_smul_left,
      ← QuadraticMap.polarBilin_apply_apply, smul_eq_mul, div_mul_cancel₀ _ hvw] at h₃
    linarith
  intro v hv
  refine (h₁ v).lt_of_ne' fun hv₀ ↦ hv ((Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun ℓ ↦ ?_)
  obtain ⟨x, r, h, hℓ, C, hC⟩ := key v
  obtain ⟨D, hD⟩ := hℓ ℓ
  -- the elements of the group near the multiples of the vector are in a finite set
  have hx (m : ℕ) : x m ∈ {x : G | Q (1 ⊗ₜ x) ≤ C} := by
    refine (hval v x r h m).trans_le ?_
    rw [hv₀, h₂ v hv₀]
    linarith [hC m]
  obtain ⟨E, hE⟩ := ((hQ C).image fun x ↦ |ℓ (1 ⊗ₜ x)|).bddAbove
  by_contra hne
  obtain ⟨m, hm⟩ := exists_nat_gt ((E + D) / |ℓ v|)
  rw [div_lt_iff₀ (abs_pos.2 hne)] at hm
  have h₃ : (m : ℝ) * ℓ v = ℓ (1 ⊗ₜ x m) + ℓ (r m) := by
    rw [← map_add, ← h m, map_smul, smul_eq_mul]
  have h₄ : (m : ℝ) * |ℓ v| ≤ E + D := by
    rw [← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), ← abs_mul, h₃]
    exact (abs_add_le _ _).trans (add_le_add (hE ⟨x m, hx m, rfl⟩) (hD m))
  linarith

end QuadraticForm
