/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Gaussian.DirichletMass

open MathlibExt Real MeasureTheory Set

/-- A source at the boundary has zero Dirichlet mass for every positive time. -/
example {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    let H := fun z : ℝ ↦ (√(4 * π * k * s))⁻¹ * exp (-(z ^ 2) / (4 * k * s))
    (∫ x in Ioi (0 : ℝ), H (x - 0) - H (x + 0)) = 0 := by
  simpa only [zero_div, intervalIntegral.integral_same, mul_zero, sub_zero, sub_self] using
    (reflected_gaussian_mass_halfline k s 0 hk hs le_rfl).2

/-- At one diffusion length the upper endpoint in the normalized integral is `1`. -/
example {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    let H := fun z : ℝ ↦ (√(4 * π * k * s))⁻¹ * exp (-(z ^ 2) / (4 * k * s))
    let d := 2 * √(k * s)
    (∫ x in Ioi (0 : ℝ), H (x - d) - H (x + d)) =
      (2 / √π) * ∫ t in (0 : ℝ)..1, exp (-(t ^ 2)) := by
  have hd : 0 < 2 * √(k * s) := by positivity
  simpa only [div_self hd.ne', sub_sub_cancel] using
    (reflected_gaussian_mass_halfline k s _ hk hs hd.le).2
