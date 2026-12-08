/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.MinuteAlveolarVentilation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bohr dead-space fraction -/

@[expose] public section

namespace WantedExt.Biology.BohrDeadSpaceFractionWanted

open Domains.Biology.Physiology.MinuteAlveolarVentilation

/-- Bohr's dead-space equation: steady-state carbon dioxide conservation across a single breath
determines the dead-space fraction `VD / VT` from the fractional dilution between alveolar and
mixed-expired carbon dioxide partial pressures. For a breath of tidal volume `VT > 0` with
dead-space volume `VD ∈ [0, VT)` and alveolar gas-exchanging volume `VT - VD > 0` (as in minute
and alveolar ventilation), with inspired gas free of carbon dioxide, no gas exchange in the
dead space, and all expired carbon dioxide coming from alveolar gas at partial pressure
`PACO2 > 0`, the mixed-expired partial pressure `PECO2` satisfies the mass balance
`minuteVentilation VT f * PECO2 = alveolarVentilation VT VD f * PACO2` at respiratory rate
`f > 0` (the page's per-breath balance `VT * PECO2 = (VT - VD) * PACO2`, scaled by `f`), and
`VD / VT = (PACO2 - PECO2) / PACO2 = 1 - PECO2 / PACO2`. Moreover `0 < PECO2 ≤ PACO2`, with
`VD / VT = 0` if and only if `PECO2 = PACO2`.

Sources: J. B. West, _Respiratory Physiology: The Essentials_, 9th ed., Lippincott Williams &
Wilkins (2012), Chapter 2 (Bohr's dead-space equation); J. Keener and J. Sneyd, _Mathematical
Physiology II: Systems Physiology_, 2nd ed., Springer (2009), Chapter 14 (dead space and
alveolar gas mass balance), https://doi.org/10.1007/978-0-387-79388-7. -/
public theorem bohr_dead_space_fraction
    (VT VD f PACO2 PECO2 : ℝ)
    (hf : 0 < f) (hT : 0 < VT) (hD0 : 0 ≤ VD) (hD : VD < VT)
    (hP : 0 < PACO2)
    (hbal : minuteVentilation VT f * PECO2 = alveolarVentilation VT VD f * PACO2) :
    VD / VT = (PACO2 - PECO2) / PACO2 ∧
    VD / VT = 1 - PECO2 / PACO2 ∧
    0 < PECO2 ∧ PECO2 ≤ PACO2 ∧
    (VD / VT = 0 ↔ PECO2 = PACO2) := by
  unfold minuteVentilation alveolarVentilation at hbal
  have hbreath : VT * PECO2 = (VT - VD) * PACO2 := by
    apply mul_right_cancel₀ hf.ne'
    calc
      (VT * PECO2) * f = VT * f * PECO2 := by ring
      _ = (VT - VD) * f * PACO2 := hbal
      _ = (VT - VD) * PACO2 * f := by ring
  have hfrac : VD / VT = (PACO2 - PECO2) / PACO2 := by
    rw [div_eq_div_iff hT.ne' hP.ne']
    calc
      VD * PACO2 = VT * PACO2 - (VT - VD) * PACO2 := by ring
      _ = VT * PACO2 - VT * PECO2 := by rw [← hbreath]
      _ = (PACO2 - PECO2) * VT := by ring
  have hfrac1 : VD / VT = 1 - PECO2 / PACO2 := by
    rw [hfrac, sub_div, div_self hP.ne']
  have hPE_pos : 0 < PECO2 := by
    have hpos : 0 < VT * PECO2 := by
      rw [hbreath]
      exact mul_pos (sub_pos.mpr hD) hP
    exact (mul_pos_iff_of_pos_left hT).mp hpos
  have hPE_le : PECO2 ≤ PACO2 := by
    have hnn : 0 ≤ VT * (PACO2 - PECO2) := by
      have hdiff : VT * (PACO2 - PECO2) = VD * PACO2 := by
        calc
          VT * (PACO2 - PECO2) = VT * PACO2 - VT * PECO2 := by ring
          _ = VT * PACO2 - (VT - VD) * PACO2 := by rw [hbreath]
          _ = VD * PACO2 := by ring
      rw [hdiff]
      exact mul_nonneg hD0 hP.le
    have hsub : 0 ≤ PACO2 - PECO2 := (mul_nonneg_iff_of_pos_left hT).mp hnn
    linarith
  have hiff : VD / VT = 0 ↔ PECO2 = PACO2 := by
    rw [hfrac, div_eq_zero_iff]
    constructor
    · intro h
      rcases h with hsub | hP0
      · linarith
      · exact absurd hP0 hP.ne'
    · intro heq
      left
      linarith
  exact ⟨hfrac, hfrac1, hPE_pos, hPE_le, hiff⟩

end WantedExt.Biology.BohrDeadSpaceFractionWanted
