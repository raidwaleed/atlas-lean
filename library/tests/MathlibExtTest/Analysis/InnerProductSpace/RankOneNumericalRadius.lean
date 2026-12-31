/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.RankOneNumericalRadius
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Tests for the numerical radius of a rank-one operator -/

open scoped InnerProductSpace
open InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.NumericalRadius
open MathlibExt.Analysis.InnerProductSpace.RankOneNumericalRadius

namespace RankOneNumericalRadiusTest

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

example (a b : H) :
    numericalRadius (rankOne ℂ a b) = (‖a‖ * ‖b‖ + ‖⟪a, b⟫_ℂ‖) / 2 :=
  numericalRadius_rankOne a b

example (a b : H) :
    ‖rankOne ℂ a b‖ = 2 * numericalRadius (rankOne ℂ a b) ↔
      rankOne ℂ a b * rankOne ℂ a b = 0 :=
  norm_rankOne_eq_two_mul_numericalRadius_iff a b

example {a b : H} (hc : 0 < ‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖) :
    ∃! ζ : ℂ, ‖ζ‖ = 1 ∧ ⟪(‖a‖ : ℂ)⁻¹ • a, ζ • (‖b‖ : ℂ)⁻¹ • b⟫_ℂ
      = (‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖ : ℂ) :=
  existsUnique_phase hc

example {a b : H} (hc : 0 < ‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζc : ⟪(‖a‖ : ℂ)⁻¹ • a, ζ • (‖b‖ : ℂ)⁻¹ • b⟫_ℂ
      = (‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖ : ℂ)) (x : H) :
    (‖x‖ = 1 ∧ ‖⟪rankOne ℂ a b x, x⟫_ℂ‖ = numericalRadius (rankOne ℂ a b)) ↔
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ x = μ • ((Real.sqrt (2 * (1 +
        ‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖)) : ℂ)⁻¹ •
          ((‖a‖ : ℂ)⁻¹ • a + ζ • (‖b‖ : ℂ)⁻¹ • b)) :=
  maximizers_rankOne_of_pos hc hζ hζc x

example {a b : H} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖ = 0) (x : H) :
    (‖x‖ = 1 ∧ ‖⟪rankOne ℂ a b x, x⟫_ℂ‖ = numericalRadius (rankOne ℂ a b)) ↔
      ∃ η θ : ℂ, ‖η‖ = 1 ∧ ‖θ‖ = 1 ∧
        x = (Real.sqrt 2 : ℂ)⁻¹ • (η • (‖a‖ : ℂ)⁻¹ • a + θ • (‖b‖ : ℂ)⁻¹ • b) :=
  maximizers_rankOne_of_eq_zero ha hb hc x

example : ∃ a b : EuclideanSpace ℂ (Fin 2), a ≠ 0 ∧ b ≠ 0 ∧ rankOne ℂ a b ≠ 0 ∧
    ‖rankOne ℂ a b‖ = 2 * numericalRadius (rankOne ℂ a b) :=
  exists_rankOne_norm_eq_two_mul_numericalRadius

-- On `ℂ`, the operator `x ↦ ⟪1, x⟫ • 1` is the identity: its numerical radius is `1`.
example : numericalRadius (rankOne ℂ (1 : ℂ) (1 : ℂ)) = 1 := by
  rw [numericalRadius_rankOne]; norm_num

-- The hypothesis `a ≠ 0` of `maximizers_rankOne_of_eq_zero` cannot be dropped: for `a = 0`
-- and `b = 1` in `ℂ`, the unit vector `1` attains `w(T) = 0`, but no vector of the stated form
-- has norm one.
example : ¬ ∀ (a b : ℂ), b ≠ 0 → ‖⟪(‖a‖ : ℂ)⁻¹ • a, (‖b‖ : ℂ)⁻¹ • b⟫_ℂ‖ = 0 → ∀ x : ℂ,
    ((‖x‖ = 1 ∧ ‖⟪rankOne ℂ a b x, x⟫_ℂ‖ = numericalRadius (rankOne ℂ a b)) ↔
      ∃ η θ : ℂ, ‖η‖ = 1 ∧ ‖θ‖ = 1 ∧
        x = (Real.sqrt 2 : ℂ)⁻¹ • (η • (‖a‖ : ℂ)⁻¹ • a + θ • (‖b‖ : ℂ)⁻¹ • b)) := by
  intro h
  have hx := (h 0 1 one_ne_zero (by simp) 1).mp ⟨by simp, by
    rw [numericalRadius_rankOne]; simp⟩
  obtain ⟨η, θ, -, hθ, heq⟩ := hx
  have := congrArg norm heq
  simp only [norm_zero, smul_zero, zero_add, norm_smul, norm_inv, Complex.norm_real, hθ,
    norm_one, inv_one, mul_one] at this
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg 2)] at this
  have h2 : Real.sqrt 2 = 1 := by
    have := congrArg (·⁻¹) this; simpa using this.symm
  have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

end RankOneNumericalRadiusTest
