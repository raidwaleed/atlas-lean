/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.FilteredSpikeRates
import Mathlib.Tactic.NormNum

/-!
**A constant-rate window.** At rate one on $[0,30]$, with $L=10$ and $S=3$, the exact
filtered mean is $1-[100(1-e^{-3})-9(1-e^{-10})]/210$. It is strictly below the mean rate.
Only values within the window are evaluated.
-/

namespace DomainsTest.Biology.Neuroscience.FilteredSpikeRates

open Domains.Biology.Neuroscience.FilteredSpikeRates Set Real MeasureTheory
open MathlibExt.Probability.PoissonPointProcess (poissonPointProcess)

private noncomputable abbrev rate : ℝ → ℝ := (Icc 0 30).indicator (fun _ ↦ 1)

private theorem on_window {u : ℝ} (hu : u ∈ Icc 0 30) : rate u = 1 := indicator_of_mem hu _

private theorem unit_mean : (⨍ u in (0 : ℝ)..30, rate u) = 1 := by
  rw [interval_average_eq_div]
  have he : (∫ u in (0 : ℝ)..30, rate u) = ∫ _ in (0 : ℝ)..30, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    exact fun _ hu ↦ on_window hu
  rw [he]
  norm_num

private theorem rate_measurable : Measurable rate := measurable_const.indicator measurableSet_Icc

private theorem rate_bounds (u : ℝ) : rate u ∈ Icc 0 1 := by
  by_cases hu : u ∈ Icc 0 30 <;> simp [rate, hu]

private noncomputable abbrev spikeLaw : Measure (Measure ℝ) :=
  poissonPointProcess (spikeIntensity 0 30 rate rate_measurable rate_bounds)

private theorem constant_rate_test : (∫ η, spikeMean 10 3 0 30 η ∂spikeLaw) =
      1 - (100 * (1 - exp (-3)) - 9 * (1 - exp (-10))) / 210 ∧
    (∫ η, spikeMean 10 3 0 30 η ∂spikeLaw) < (⨍ u in (0 : ℝ)..30, rate u) := by
  have hev := (expected_spikeMean (L := 10) (S := 3) (a := 0) (b := 30) (by norm_num)
    (by norm_num) (by norm_num) rate_measurable rate_bounds).2
  rw [show (∫ η, spikeMean 10 3 0 30 η ∂spikeLaw) = _ from hev]
  have hd := boundary_defect (L := 10) (S := 3) (a := 0) (b := 30) (by norm_num)
    (by norm_num) (by norm_num) rate_measurable rate_bounds
  have hi : (∫ u in (0 : ℝ)..30, rate u * tailMass 10 3 (30 - u)) =
      ∫ u in (0 : ℝ)..30, tailMass 10 3 (30 - u) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    intro u hu
    simp [on_window hu]
  rw [unit_mean, hi, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
    tailMass_integral (by norm_num) (by norm_num)] at hd
  norm_num only at hd
  have hform : (⨍ t in (0 : ℝ)..30, filtered 10 3 0 rate t) =
      1 - (100 * (1 - exp (-3)) - 9 * (1 - exp (-10))) / 210 := by linarith
  refine ⟨hform, ?_⟩
  rw [hform, unit_mean]
  have hsmall : exp (-3) ≤ 1 / 4 := by
    rw [show (-3 : ℝ) = -(3 : ℝ) from rfl, exp_neg, one_div, inv_le_inv₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (3 : ℝ)]
  linarith [exp_pos (-10)]

end DomainsTest.Biology.Neuroscience.FilteredSpikeRates
