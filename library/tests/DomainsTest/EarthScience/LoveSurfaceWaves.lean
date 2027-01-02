/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.LoveSurfaceWaves
import Mathlib.Tactic.NormNum

/-!
# Boundary cases for Love waves

Equal shear speeds do not trap a wave. At the first overtone cutoff, the upper endpoint
can satisfy the tangent equation but does not contribute a second admissible speed.
-/

open Real Set WantedExt.EarthScience.SeismicWavesSourcesFreeOscillationsWanted

example (ρ μ H : ℝ) (hρ : 0 < ρ) (hμ : 0 < μ) (hH : 0 < H) :
    ¬ ∃ k ω u v, IsLoveWave ρ μ ρ μ H k ω u v := by
  rw [(love_surface_wave_dispersion_theorem ρ μ ρ μ H hρ hμ hρ hμ hH).1]
  exact lt_irrefl _

-- For unit moduli and densities 2 and 1, the maximum vertical slowness is 1.
example : loveDispersion 1 1 (√(1 / 2)) 1 1 π 1 ∧
    {c | c ∈ Ioo (√(1 / 2)) 1 ∧ loveDispersion 1 1 (√(1 / 2)) 1 1 π c}.ncard = 1 := by
  have hs : (√(1 / 2)) ^ 2 = (1 / 2 : ℝ) := sq_sqrt (by norm_num)
  have hb : √(1 / 2) < 1 := by
    simpa only [sqrt_one] using sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)
  have hmax : √(1 / (√(1 / 2)) ^ 2 - 1 / (1 : ℝ) ^ 2) = 1 := by rw [hs]; norm_num
  have h := (love_surface_wave_dispersion_theorem 2 1 1 1 1 (by norm_num) one_pos one_pos
    one_pos one_pos).2.2.2 (by simpa using hb)
  constructor
  · norm_num [loveDispersion, hs]
  · simpa only [div_one, sqrt_one, hmax, mul_one, div_self pi_pos.ne', Nat.ceil_one]
      using h.1 π pi_pos
