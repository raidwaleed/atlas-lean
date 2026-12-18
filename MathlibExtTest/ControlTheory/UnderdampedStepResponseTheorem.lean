/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.UnderdampedStepResponseTheorem
import Mathlib.Tactic.NormNum

/-!
# Tests for `ControlTheory.UnderdampedStep.solution_and_overshoot`
-/

namespace ControlTheory.UnderdampedStep.Test

/-- Positive test at `ω = 2` and `ζ = 3 / 5`, where `r = 4 / 5`, `b = 8 / 5`, `a = 6 / 5`,
verifying the peak time `5π / 8` and overshoot `exp (-3π / 4)`. -/
theorem solution_and_overshoot_concrete :
    let ω : ℝ := 2
    let ζ : ℝ := 3 / 5
    let b := frequency ω ζ
    let x := response (ζ * ω) b
    IsSolution ω ζ x (velocity (ζ * ω) b) ∧
      IsMaxOn x (Set.Ici 0) (5 * Real.pi / 8) ∧
      x (5 * Real.pi / 8) - 1 = Real.exp (-(3 * Real.pi / 4)) := by
  intro ω ζ b x
  have h := solution_and_overshoot (ω := ω) (ζ := ζ) (by norm_num [ω]) (by norm_num [ζ])
    (by norm_num [ζ])
  have hr : Real.sqrt (1 - ζ ^ 2) = 4 / 5 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num [ζ]) (by norm_num)]
    norm_num [ζ]
  have hb : b = 8 / 5 := by
    dsimp only [b, frequency]
    rw [hr]
    norm_num [ω]
  have hpi : Real.pi / b = 5 * Real.pi / 8 := by
    rw [hb]
    ring
  refine ⟨h.1, hpi ▸ h.2.2.2.2.2.2.1, ?_⟩
  have hov := h.2.2.2.2.2.2.2
  rw [hpi, hr] at hov
  convert hov using 2
  dsimp only [ζ]
  ring

/-- Boundary test when `ζ < 1` is dropped (`ω = 1, ζ = 1`): `frequency 1 1 = 0`, so
`Real.pi / frequency 1 1 = 0` is not positive and fails the `IsLeast` stationary-point claim. -/
theorem boundary_critically_damped_fails_isLeast :
    let ω : ℝ := 1
    let ζ : ℝ := 1
    0 < ω ∧ 0 < ζ ∧
      ¬IsLeast {t : ℝ | 0 < t ∧ velocity (ζ * ω) (frequency ω ζ) t = 0}
        (Real.pi / frequency ω ζ) := by
  intro ω ζ
  refine ⟨by norm_num [ω], by norm_num [ζ], ?_⟩
  intro hleast
  have hf : frequency ω ζ = 0 := by simp [frequency, ω, ζ]
  have hpos := hleast.1.1
  rw [hf, div_zero] at hpos
  exact lt_irrefl 0 hpos

end ControlTheory.UnderdampedStep.Test
