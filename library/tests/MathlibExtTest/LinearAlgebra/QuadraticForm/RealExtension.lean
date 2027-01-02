/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.QuadraticForm.RealExtension
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for `MathlibExt.LinearAlgebra.QuadraticForm.RealExtension`

* The quadratic form on `ℝ ⊗ (ℤ × ℤ)` with the values `a ^ 2 + a * b + b ^ 2` at the elements
  `1 ⊗ (a, b)` is positive definite.
* There is a quadratic form on `ℝ ⊗ (ℤ × ℤ)` which is not positive definite, although its values at
  all the elements `1 ⊗ (a, b)` with `(a, b) ≠ (0, 0)` are positive: the values are
  `(a + b * √2) ^ 2`. So the hypothesis of `QuadraticForm.posDef_of_forall_finite` cannot be
  replaced by the positivity on the group. -/

public section

open TensorProduct

example {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] (ℤ × ℤ))}
    (hQ : ∀ a b : ℤ, Q (1 ⊗ₜ (a, b)) = a ^ 2 + a * b + b ^ 2) : Q.PosDef := by
  refine QuadraticForm.posDef_of_forall_finite fun B ↦ ?_
  refine ((Set.finite_Icc (-⌊2 * B⌋) ⌊2 * B⌋).prod (Set.finite_Icc (-⌊2 * B⌋) ⌊2 * B⌋)).subset ?_
  rintro ⟨a, b⟩ hab
  have h₁ : (a : ℝ) ^ 2 + a * b + b ^ 2 ≤ B := (hQ a b).symm.trans_le hab
  have key (c : ℤ) (hc : (c : ℝ) ^ 2 ≤ 2 * B) : c ∈ Set.Icc (-⌊2 * B⌋) ⌊2 * B⌋ := by
    have h₂ : |c| ≤ ⌊2 * B⌋ := by
      refine Int.le_floor.2 (le_trans ?_ hc)
      have h₃ : |c| ≤ c ^ 2 := by
        rw [← sq_abs]
        exact Int.le_self_sq _
      exact_mod_cast h₃
    exact ⟨(abs_le.1 h₂).1, (abs_le.1 h₂).2⟩
  exact ⟨key a (by nlinarith [sq_nonneg ((a : ℝ) + b), sq_nonneg (b : ℝ)]),
    key b (by nlinarith [sq_nonneg ((a : ℝ) + b), sq_nonneg (a : ℝ)])⟩

example : ∃ Q : QuadraticForm ℝ (ℝ ⊗[ℤ] (ℤ × ℤ)), (∀ x ≠ 0, 0 < Q (1 ⊗ₜ x)) ∧ ¬ Q.PosDef := by
  obtain ⟨Q, hQ, -⟩ := QuadraticForm.existsUnique_tmul_eq
    (q := fun x : ℤ × ℤ ↦ ((x.1 : ℝ) + x.2 * √2) ^ 2) fun x y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      push_cast
      ring
  refine ⟨Q, fun x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [hQ]
    refine sq_pos_of_ne_zero fun h ↦ hx ?_
    have h₁ : x.2 = 0 := by
      by_contra hne
      refine irrational_sqrt_two ⟨-x.1 / x.2, ?_⟩
      have h₃ : (x.2 : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast
      rw [div_eq_iff h₃]
      linarith
    rw [h₁, Int.cast_zero, zero_mul, add_zero] at h
    exact Prod.ext (by exact_mod_cast h) h₁
  · -- a zero of the form
    let v : ℝ ⊗[ℤ] (ℤ × ℤ) := √2 • 1 ⊗ₜ (1, 0) + (-1 : ℝ) • 1 ⊗ₜ (0, 1)
    have hv : v ≠ 0 := fun h₀ ↦ by
      have h₃ := congrArg (LinearMap.liftBaseChange ℝ
        ((Int.castAddHom ℝ).comp (AddMonoidHom.fst ℤ ℤ)).toIntLinearMap) h₀
      simp [v] at h₃
    have h₃ : Q (1 ⊗ₜ (1, 0) + 1 ⊗ₜ (0, 1)) = (1 + √2) ^ 2 := by
      rw [← TensorProduct.tmul_add, hQ]
      norm_num
    have h₄ : QuadraticMap.polar Q (1 ⊗ₜ (1, 0)) (1 ⊗ₜ (0, 1)) = 2 * √2 := by
      rw [QuadraticMap.polar, h₃, hQ, hQ]
      push_cast
      ring
    have h₅ : Q v = 0 := by
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, h₄, hQ, hQ]
      simp only [smul_eq_mul]
      push_cast
      ring
    exact (h v hv).ne' h₅
