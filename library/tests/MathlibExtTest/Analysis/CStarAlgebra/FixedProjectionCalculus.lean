/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.CStarAlgebra.FixedProjectionCalculus

/-! # Tests for the fixed idempotent and its complementary part -/

open MathlibExt.Analysis.Normed.Algebra

-- The complementary summand can be nonzero at every finite stage.
example (n : ℕ) : ((1, (1 : ℝ) / 2) : ℝ × ℝ) ^ (n + 1) - (1, 0) =
    ((0, (1 : ℝ) / 2) : ℝ × ℝ) ^ (n + 1) := by
  have h := pow_succ_sub_eq_sub_pow_of_mul_eq (A := ((1, 1 / 2) : ℝ × ℝ))
    (P := (1, 0)) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) n
  rw [h, show ((1, 1 / 2) : ℝ × ℝ) - (1, 0) = (0, 1 / 2) by ext <;> simp]

section Algebra

variable {B : Type*} [Ring B] [Algebra ℂ B] {A P : B}

-- This direction uses no equation for P * A.
example (hp : P * P = P) (hap : A * P = P) {z : ℂ} (hz : z ∈ spectrum ℂ A)
    (hz₀ : z ≠ 0) : z = 1 ∨ z ∈ spectrum ℂ (A - P) := by
  by_cases hz₁ : z = 1
  · exact Or.inl hz₁
  exact Or.inr ((spectrum.mem_iff_sub_mem_of_mul_eq_idempotent hp hap hz₀ hz₁).mp hz)

-- A nonzero right factor suffices here, even when it is not idempotent.
example (hp : P ≠ 0) (hap : A * P = P) : (1 : ℂ) ∉ resolventSet ℂ A :=
  spectrum.one_mem_of_mul_eq_nonzero hp hap

-- After removing the scalar part, the resolvent annihilates the fixed summand.
example (hp : P * P = P) (hap : A * P = P) (hpa : P * A = P)
    {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) (hz : z ∈ resolventSet ℂ (A - P)) :
    (resolvent A z - (z - 1)⁻¹ • P) * P = 0 := by
  rw [spectrum.resolvent_eq_smul_add_mul_one_sub_of_mul_eq_idempotent hp hap hpa hz₀ hz₁ hz,
    add_sub_cancel_left, mul_assoc, sub_mul, one_mul, hp, sub_self, mul_zero]

end Algebra

-- The cutoff acts as the identity on the fixed range and kills its complement.
example {B : Type*} [CStarAlgebra B] [NormOneClass B] {A P : B} (ha : IsSelfAdjoint A)
    (hp : P * P = P) (hap : A * P = P) (hpa : P * A = P) (hgap : ‖A - P‖ < 1)
    (f : ℝ → ℝ) (hf : Continuous f) (h₁ : f 1 = 1)
    (h₀ : ∀ t ∈ spectrum ℝ A, t ≠ 1 → f t = 0) :
    cfc (p := IsSelfAdjoint) f A * P = P ∧ cfc (p := IsSelfAdjoint) f A * (1 - P) = 0 := by
  rw [CStarAlgebra.cfc_eq_projection_of_fixed_gap ha hp hap hpa hgap f hf h₁ h₀,
    mul_sub, mul_one, hp, sub_self]
  exact ⟨rfl, rfl⟩
