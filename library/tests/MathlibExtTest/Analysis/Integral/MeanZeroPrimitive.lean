/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Integral.MeanZeroPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp

/-! # Endpoint values and the midpoint extremizer -/

open MeasureTheory Real Set MathlibExt

-- Lebesgue measure ignores the difference between open and half-open intervals.
example {h : ℝ → ℂ} (hh : MemLp h 2 (volume.restrict (Ioo 0 π)))
    (h0 : (∫ t in (0 : ℝ)..π, h t) = 0) :
    (∫ t in (0 : ℝ)..0, h t) = 0 ∧ (∫ t in (0 : ℝ)..π, h t) = 0 := by
  rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo] at h0
  obtain ⟨hl, hr, _⟩ := mean_zero_primitive_sharp.1 h hh h0
  rw [intervalIntegral.integral_of_le le_rfl, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
  exact ⟨hl, hr⟩

-- At the midpoint the squared norm and the value of the primitive are both π / 4.
example :
    let h := fun t : ℝ ↦ (Ioo 0 (π / 2)).indicator (fun _ ↦ (1 : ℂ)) t - 1 / 2
    (∫ t in Ioo 0 π, h t) = 0 ∧ (∫ t in Ioo 0 (π / 2), h t) = ↑(π / 4) ∧
      (∫ t in Ioo 0 π, ‖h t‖ ^ 2) = π / 4 := by
  have hx : π / 2 ∈ Ioo 0 π := ⟨half_pos pi_pos, half_lt_self pi_pos⟩
  obtain ⟨_, hz, hv, hn, _⟩ := mean_zero_primitive_sharp.2 _ hx
  have hx' : π / 2 / π = 1 / 2 := by field_simp
  have hc : π / 2 * (π - π / 2) / π = π / 4 := by field_simp; norm_num
  simpa only [hx', hc, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    And.intro hz (And.intro hv hn)
