/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-qubit Hardy function on the simplex

The scalar optimization is independent of the choice of states and measurements.
-/

public section

namespace HardySimplex

open scoped goldenRatio

/-- For nonnegative reals `X, Y, Z` with sum one and both `X + Z` and `Y + Z` positive,
the Hardy function `X Y Z / ((X + Z) (Y + Z))` is at most `(5√5 - 11)/2 = φ⁻⁵`, where
`φ = (1 + √5)/2`. Equality holds exactly at `X = Y = φ⁻² = (3 - √5)/2` and
`Z = φ⁻³ = √5 - 2`.

Source: derived here. -/
lemma sharp_probability_bound :
    (5 * √5 - 11) / 2 = (φ ^ 5)⁻¹ ∧ (φ ^ 2)⁻¹ = (3 - √5) / 2 ∧ (φ ^ 3)⁻¹ = √5 - 2 ∧
    ∀ X Y Z : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ Z → X + Y + Z = 1 → 0 < X + Z → 0 < Y + Z →
      let p := X * Y * Z / ((X + Z) * (Y + Z))
      p ≤ (5 * √5 - 11) / 2 ∧
        (p = (5 * √5 - 11) / 2 ↔ X = (φ ^ 2)⁻¹ ∧ Y = (φ ^ 2)⁻¹ ∧ Z = (φ ^ 3)⁻¹) := by
  have h₂ : (φ ^ 2)⁻¹ = 2 - φ := by
    rw [← inv_pow, Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq, ← Real.one_sub_goldenConj]
    ring
  have h₃ : (φ ^ 3)⁻¹ = 2 * φ - 3 := by
    rw [pow_succ, mul_inv, h₂, Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    linear_combination -Real.goldenRatio_sq
  have h₅ : (φ ^ 5)⁻¹ = 5 * φ - 8 := by
    rw [show 5 = 2 + 3 from rfl, pow_add, mul_inv, h₂, h₃]
    linear_combination -2 * Real.goldenRatio_sq
  rw [show (5 * √5 - 11) / 2 = 5 * φ - 8 by rw [Real.goldenRatio]; ring]
  refine ⟨h₅.symm, by rw [h₂, Real.goldenRatio]; ring, by rw [h₃, Real.goldenRatio]; ring, ?_⟩
  intro X Y Z hX hY hZ hs hXZ hYZ p
  have hD := mul_pos hXZ hYZ
  have hw : 0 < (1 + Z) ^ 2 := by positivity
  have ht := mul_pos hD (sub_pos.mpr (show Z < φ by linarith [Real.one_lt_goldenRatio]))
  -- The two terms measure deviation from the optimal Z and from symmetry in X and Y.
  have gap : ((5 * φ - 8) * ((X + Z) * (Y + Z)) - X * Y * Z) * (1 + Z) ^ 2 =
      (Z - (2 * φ - 3)) ^ 2 * ((X + Z) * (Y + Z) * (φ - Z)) + (Z * (X - Y)) ^ 2 := by
    have cubic : (5 * φ - 8) * (1 + Z) ^ 2 - Z * (1 - Z) ^ 2 =
        (Z - (2 * φ - 3)) ^ 2 * (φ - Z) := by
      linear_combination (8 * Z + 8 - 4 * φ) * Real.goldenRatio_sq
    rw [show (X + Z) * (Y + Z) = X * Y + Z by linear_combination Z * hs]
    linear_combination (X * Y + Z) * cubic - Z ^ 2 * (1 - Z + X + Y) * hs
  have h₁ := mul_nonneg (sq_nonneg (Z - (2 * φ - 3))) ht.le
  have h₀ := sq_nonneg (Z * (X - Y))
  unfold p
  rw [div_le_iff₀ hD, div_eq_iff_mul_eq hD.ne', ← sub_nonneg, ← sub_eq_zero,
    ← mul_nonneg_iff_of_pos_right hw, ← mul_eq_zero_iff_right hw.ne', gap]
  refine ⟨add_nonneg h₁ h₀, ?_⟩
  rw [add_eq_zero_iff_of_nonneg h₁ h₀, mul_eq_zero_iff_right ht.ne', sq_eq_zero_iff,
    sub_eq_zero, sq_eq_zero_iff, mul_eq_zero, sub_eq_zero, h₂, h₃]
  constructor
  · rintro ⟨hz, hxy⟩
    have hzpos : 0 < Z := by rw [hz, ← h₃]; exact inv_pos.mpr (pow_pos Real.goldenRatio_pos _)
    have heq := hxy.resolve_left hzpos.ne'
    exact ⟨by linarith, by linarith, hz⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨hz, Or.inr (hx.trans hy.symm)⟩

end HardySimplex
