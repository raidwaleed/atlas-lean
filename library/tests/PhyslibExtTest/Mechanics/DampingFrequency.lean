/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.DampingFrequency
import Mathlib.Tactic.NormNum

/-!
# Damping frequency checks

## i. Unit mass and stiffness

The natural frequency is one and the critical damping coefficient is two.
-/

open DampingFrequency Filter Set PhyslibExt.Mechanics.OscillatorResponse
open scoped Topology

example : StrictAntiOn (fun c : ℝ => Real.sqrt (1 - (c / 2) ^ 2)) (Ioo 0 2) := by
  simpa [atlasNaturalFrequency, atlasDamping] using
    (frequency_strictAnti_limits 1 1 zero_lt_one zero_lt_one).1

example : Tendsto (fun c : ℝ => Real.sqrt (1 - (c / 2) ^ 2)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun c : ℝ => Real.sqrt (1 - (c / 2) ^ 2)) (𝓝[<] 2) (𝓝 0) := by
  simpa [atlasNaturalFrequency, atlasDamping] using
    (frequency_strictAnti_limits 1 1 zero_lt_one zero_lt_one).2.2

/-! ## ii. Unequal mass and stiffness -/

-- Mass two and stiffness eight give natural frequency two and critical coefficient eight.
example {c : ℝ} (hc : c ∈ Ioo 0 8) :
    0 < Real.sqrt (4 - (c / 4) ^ 2) ∧ Real.sqrt (4 - (c / 4) ^ 2) < 2 := by
  have hcrit : 2 * Real.sqrt (2 * 8) = 8 := by
    rw [show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hω : atlasNaturalFrequency 2 8 = 2 := by
    rw [atlasNaturalFrequency, show (8 : ℝ) / 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h := (frequency_strictAnti_limits 2 8 zero_lt_two (by norm_num)).2.1 c (hcrit.symm ▸ hc)
  simpa only [hω, atlasDamping, show (2 : ℝ) ^ 2 = 4 by norm_num,
    show (2 : ℝ) * 2 = 4 by norm_num] using h
