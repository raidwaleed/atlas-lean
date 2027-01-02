/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Gaussian.TranslateBound

open MathlibExt MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {t : ℝ≥0} (ht : 0 < t) (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun (fun ω => Y ω - X ω) X μ)
    (hlaw : μ.map (fun ω => Y ω - X ω) = gaussianReal 0 t)

include ht hX hY hind hlaw

example (J : Set ℝ) (hJ : MeasurableSet J) (hfin : volume J ≠ ∞) (a : ℝ) :
    μ.real {ω | Y ω + a ∈ J} ≤ volume.real J / Real.sqrt (2 * π * (t : ℝ)) := by
  have h := (independent_normal_shift_mass_le μ X Y t ht hX hY hind hlaw).1
    ((· + a) ⁻¹' J) ((measurable_id.add_const a) hJ) (by rwa [measure_preimage_add_right])
  rw [measureReal_def volume, measure_preimage_add_right] at h
  exact h

example (d : ℝ) (hd : 0 ≤ d) :
    ∀ a : ℝ, μ.real (Y ⁻¹' Icc a (a + d)) ≤ d / Real.sqrt (2 * π * (t : ℝ)) := by
  intro a
  have h := (independent_normal_shift_mass_le μ X Y t ht hX hY hind hlaw).1
    (Icc a (a + d)) measurableSet_Icc (by simp [Real.volume_Icc])
  rwa [Real.volume_real_Icc_of_le (le_add_of_nonneg_right hd), add_sub_cancel_left] at h

example (y : ℝ) : μ.map Y {y} = 0 := by
  rw [Measure.map_apply hY (measurableSet_singleton y)]
  exact (independent_normal_shift_mass_le μ X Y t ht hX hY hind hlaw).2 y
