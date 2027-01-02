/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMomentsRiemannZetaEighthMomentFiveEighthsLe

namespace MathlibExtTest.NumberTheory.GcdSumMomentsRiemannZetaEighthMomentFiveEighthsLe

open Complex

/-- The bound on `[T/2, T]` gives the same bound on the dyadic range `[T, 2T]` for all large
`T`. -/
example : ∃ C : ℝ, ∀ᶠ T in Filter.atTop,
    ∫ t in T..2 * T, ‖riemannZeta (5 / 8 + t * I)‖ ^ 8 ≤ C * T * Real.log (2 * T) ^ 38 := by
  obtain ⟨C, T₀, h⟩ := MetaMathlibExt.riemannZeta_eighth_moment_five_eighths_le
  refine ⟨2 * C, Filter.eventually_atTop.mpr ⟨max T₀ 0, fun T hT => ?_⟩⟩
  have hT₀ : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 ≤ T := (le_max_right _ _).trans hT
  have h2 := h (2 * T) (by linarith)
  rw [show 2 * T / 2 = T by ring] at h2
  exact h2.trans (le_of_eq (by ring))

/-- The threshold can be taken beyond any given point. -/
example (H : ℝ) : ∃ C T₀ : ℝ, H ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    ∫ t in T / 2..T, ‖riemannZeta (5 / 8 + t * I)‖ ^ 8 ≤ C * T * Real.log T ^ 38 := by
  obtain ⟨C, T₀, h⟩ := MetaMathlibExt.riemannZeta_eighth_moment_five_eighths_le
  exact ⟨C, max T₀ H, le_max_right _ _, fun T hT => h T ((le_max_left _ _).trans hT)⟩

end MathlibExtTest.NumberTheory.GcdSumMomentsRiemannZetaEighthMomentFiveEighthsLe
