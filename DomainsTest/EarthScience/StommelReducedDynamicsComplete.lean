/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.StommelReducedDynamicsComplete
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace DomainsTest.EarthScience.StommelReducedDynamicsComplete

open _root_.EarthScience

/-- Positive nonzero test for `stommel_nondimensional_reduced_dynamics`:
concrete equal-volume two-box trajectory (`V = k = alpha = beta = d = 1`, `DeltaT0 = 2`,
`FS = 3`, `q = 1`, `S1 s = 2 + (3/2) * s`, `S2 s = 1 - (3/2) * s` at `t = 0`) in the
thermally driven regime (`y 0 = 1 / 2 < 1`, `qStar = 1 / 2 > 0`, `lambda = 4`, `mu = 3`,
`dy/dtau = 3 / 2`). -/
theorem stommel_positive_thermally_driven :
    let S1 : ℝ → ℝ := fun s => 2 + (3 / 2) * s
    let S2 : ℝ → ℝ := fun s => 1 - (3 / 2) * s
    let y : ℝ → ℝ := fun tau => 1 * (S1 (tau / 1) - S2 (tau / 1)) / (1 * 2)
    y 0 = 1 / 2 ∧ HasDerivAt y (3 / 2) 0 ∧ (1 : ℝ) / (1 * 1 * 2) = 1 - y 0 := by
  intro S1 S2 y
  have h1 : HasDerivAt S1
      ((3 - |(1 : ℝ)| * (S1 0 - S2 0) - 1 * 1 / 2 * (S1 0 - S2 0)) / 1) 0 := by
    have hd : HasDerivAt S1 (3 / 2 : ℝ) 0 := by
      simpa [S1] using ((hasDerivAt_id (0 : ℝ)).const_mul (3 / 2 : ℝ)).const_add 2
    convert hd using 1
    simp only [S1, S2, mul_zero, add_zero, sub_zero]
    norm_num
  have h2 : HasDerivAt S2
      ((-3 + |(1 : ℝ)| * (S1 0 - S2 0) + 1 * 1 / 2 * (S1 0 - S2 0)) / 1) 0 := by
    have hd : HasDerivAt S2 (-(3 / 2 : ℝ)) 0 := by
      simpa [S2] using ((hasDerivAt_id (0 : ℝ)).const_mul (3 / 2 : ℝ)).const_sub 1
    convert hd using 1
    simp only [S1, S2, mul_zero, add_zero, sub_zero]
    norm_num
  have hRes := stommel_nondimensional_reduced_dynamics
    1 1 1 1 2 1 3 1 0 S1 S2
    one_pos one_pos one_pos one_pos two_pos one_pos (by norm_num)
    (by norm_num [S1, S2]) (by norm_num [S1, S2]) h1 h2
  have hy0 : y 0 = 1 / 2 := by
    have h : y (1 * 0) = 1 * (S1 0 - S2 0) / (1 * 2) := hRes.2.2.2.2.1
    rw [mul_zero] at h
    rw [h]
    simp only [S1, S2, mul_zero, add_zero, sub_zero]
    norm_num
  have hdy : HasDerivAt y (3 / 2) 0 := by
    have h : HasDerivAt y
        (2 * 1 * 3 / (1 * 1 * 1 * 2) -
          y (1 * 0) * (1 + 2 * 1 * 1 * 2 / (1 * 1) * |1 - y (1 * 0)|)) (1 * 0) :=
      hRes.2.2.2.2.2.2.1
    rw [mul_zero, hy0] at h
    convert h using 1
    norm_num
  have hq : (1 : ℝ) / (1 * 1 * 2) = 1 - y 0 := by
    simpa only [mul_zero] using hRes.2.2.2.2.2.2.2.1
  exact ⟨hy0, hdy, hq⟩

/-- Genuine negative boundary test: dropping `hDeltaS : 0 ≤ S1 t - S2 t` while keeping every
positivity, transport, and budget-derivative hypothesis (`S1 0 - S2 0 = -1 < 0`, `q = 3`,
`S1 s = 1 + (13/2) * s`, `S2 s = 2 - (13/2) * s`) yields `y 0 = -1 / 2 < 0`, violating
`0 ≤ y tau`. -/
theorem stommel_fails_negative_salinity_contrast :
    let S1 : ℝ → ℝ := fun s => 1 + (13 / 2) * s
    let S2 : ℝ → ℝ := fun s => 2 - (13 / 2) * s
    let y : ℝ → ℝ := fun tau => 1 * (S1 (tau / 1) - S2 (tau / 1)) / (1 * 2)
    (3 : ℝ) = 1 * (1 * 2 - 1 * (S1 0 - S2 0)) ∧
      HasDerivAt S1
        ((3 - |(3 : ℝ)| * (S1 0 - S2 0) - 1 * 1 / 2 * (S1 0 - S2 0)) / 1) 0 ∧
      HasDerivAt S2
        ((-3 + |(3 : ℝ)| * (S1 0 - S2 0) + 1 * 1 / 2 * (S1 0 - S2 0)) / 1) 0 ∧
      ¬ (0 ≤ y 0) := by
  intro S1 S2 y
  refine ⟨by simp [S1, S2]; norm_num, ?_, ?_, ?_⟩
  · have hd : HasDerivAt S1 (13 / 2 : ℝ) 0 := by
      simpa [S1] using ((hasDerivAt_id (0 : ℝ)).const_mul (13 / 2 : ℝ)).const_add 1
    convert hd using 1
    simp only [S1, S2, mul_zero, add_zero, sub_zero]
    norm_num
  · have hd : HasDerivAt S2 (-(13 / 2 : ℝ)) 0 := by
      simpa [S2] using ((hasDerivAt_id (0 : ℝ)).const_mul (13 / 2 : ℝ)).const_sub 2
    convert hd using 1
    simp only [S1, S2, mul_zero, add_zero, sub_zero]
    norm_num
  · simp only [y, S1, S2, zero_div, mul_zero, add_zero, sub_zero]
    norm_num

end DomainsTest.EarthScience.StommelReducedDynamicsComplete
