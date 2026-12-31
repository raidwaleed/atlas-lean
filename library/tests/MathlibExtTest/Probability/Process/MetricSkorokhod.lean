/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.MetricSkorokhod

open Set

/-- The terminal time belongs to the countable set exactly when the path jumps there. -/
example {E : Type*} [MetricSpace E] {T : ℝ} (hT : 0 < T)
    (x : Icc (0 : ℝ) T → E) (hx : IsCadlag x) :
    let last : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
    let D := {t | ¬ ContinuousAt x t}
    D.Countable ∧ (last ∈ D ↔ x.leftLim last ≠ x last) := by
  intro last D
  refine ⟨MathlibExt.countable_discontinuities_of_cadlag hT x hx, not_congr ?_⟩
  refine ⟨fun h => h.continuousWithinAt.leftLim_eq, fun h => ?_⟩
  apply continuousAt_iff_continuous_left'_right'.mpr
  have hl := hx.tendsto_nhdsLT_leftLim last
  rw [h] at hl
  exact ⟨hl, hx.isRightContinuous last⟩
