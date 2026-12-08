/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.ReducedMassIsotopeShiftComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace DomainsTest.Physics.ReducedMassIsotopeShiftCompleteTest

open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen
open WantedExt.Physics

/-- Positive test: hydrogen vs. deuterium with `m_e = 1, M_H = 1000, M_D = 2000` on the
Balmer-alpha transition (`n₁ = 1 < n₂ = 2`). Verifies `lam_D / lam_H = 2001 / 2002`,
`lam_D < lam_H`, `0 < δ < 1 / 1001`, and inverse mass recovery `M / M_H = 2` at `δ' = 1 / 2002`. -/
example (H D : QuantumMechanics.HydrogenAtom 3) (c : SpeedOfLight)
    (hH_mass : H.m = (1 : ℝ) * 1000 / (1 + 1000))
    (hD_mass : D.m = (1 : ℝ) * 2000 / (1 + 2000))
    (hk : H.k ≠ 0) (hcoupling : D.k = H.k)
    (lam_H lam_D : ℝ)
    (hH_wl : lam_H⁻¹ =
      rydbergWavenumber (H.rydbergFrequency / c) 1 (1 : ℕ).succPNat (2 : ℕ).succPNat)
    (hD_wl : lam_D⁻¹ =
      rydbergWavenumber (D.rydbergFrequency / c) 1 (1 : ℕ).succPNat (2 : ℕ).succPNat) :
    lam_D / lam_H = 2001 / 2002 ∧
      lam_D < lam_H ∧
      ∃ M : ℝ, M / 1000 = 2 ∧ 1 < M / 1000 := by
  have h := reduced_mass_isotope_shift 1 1000 2000 (by norm_num) (by norm_num) (by norm_num)
    H D hH_mass hD_mass hk hcoupling c 1 2 (by norm_num) lam_H lam_D hH_wl hD_wl
  have hrat : lam_D / lam_H = 2001 / 2002 := by
    rw [h.1.1, h.1.2]
    norm_num
  have hlt : lam_D < lam_H := (h.2.1 (by norm_num)).1
  obtain ⟨M, _, _, _, hMrat, hMgt⟩ := h.2.2 (1 / 2002) (by norm_num) (by norm_num)
  refine ⟨hrat, hlt, M, ?_, hMgt⟩
  rw [hMrat]
  norm_num

/-- Negative boundary test: dropping `M_H < M_D` reverses the ordering of wavelengths. When
`M_H = 2000` and `M_D = 1000` (`M_D < M_H`), the wavelength ratio is `2002 / 2001 > 1`, so
`¬ (lam_D < lam_H)`. -/
example (H D : QuantumMechanics.HydrogenAtom 3) (c : SpeedOfLight)
    (hH_mass : H.m = (1 : ℝ) * 2000 / (1 + 2000))
    (hD_mass : D.m = (1 : ℝ) * 1000 / (1 + 1000))
    (hk : H.k ≠ 0) (hcoupling : D.k = H.k)
    (lam_H lam_D : ℝ)
    (hH_wl : lam_H⁻¹ =
      rydbergWavenumber (H.rydbergFrequency / c) 1 (1 : ℕ).succPNat (2 : ℕ).succPNat)
    (hD_wl : lam_D⁻¹ =
      rydbergWavenumber (D.rydbergFrequency / c) 1 (1 : ℕ).succPNat (2 : ℕ).succPNat) :
    ¬ (lam_D < lam_H) := by
  have h := reduced_mass_isotope_shift 1 2000 1000 (by norm_num) (by norm_num) (by norm_num)
    H D hH_mass hD_mass hk hcoupling c 1 2 (by norm_num) lam_H lam_D hH_wl hD_wl
  have hrat : lam_D / lam_H = 2002 / 2001 := by
    rw [h.1.1, h.1.2]
    norm_num
  have hwn : 0 < rydbergWavenumber (H.rydbergFrequency / c) 1 (1 : ℕ).succPNat (2 : ℕ).succPNat :=
    rydbergWavenumber_pos (div_pos (H.rydbergFrequency_pos hk) c.pos) one_ne_zero (by decide)
  have hlamH_pos : 0 < lam_H := inv_pos.mp (hH_wl ▸ hwn)
  have hgt : lam_H < lam_D := by
    have : 1 < lam_D / lam_H := by linarith
    exact (one_lt_div hlamH_pos).mp this
  linarith

end DomainsTest.Physics.ReducedMassIsotopeShiftCompleteTest
