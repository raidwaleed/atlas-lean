/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.OppositeWaves

/-! # Cancellation at the endpoint and a single wave with negative frequency -/

open Complex (exp I)
open Filter MeasureTheory OppositeWaves Set
open scoped ENNReal Topology

example : ¬ Tendsto (fun x : ℝ => exp (x * I) - exp (-x * I)) atTop (𝓝 0) := by
  simpa [sub_eq_add_neg] using
    ((opposite_waves_not_square_integrable 1 0 1 (-1) (fun _ => 0) one_ne_zero
      (.inl one_ne_zero)).1 measurable_const tendsto_const_nhds).1

example (a : ℝ) (r : ℝ → ℂ) (hm : Measurable fun x : Iic a => r x.val)
    (hr : Tendsto r atBot (𝓝 0)) :
    (∫⁻ x in Iic a, ENNReal.ofReal (‖exp (x * I) + r x‖ ^ 2)) = ∞ := by
  simpa using ((opposite_waves_not_square_integrable (-1) a 0 1 r
    (neg_ne_zero.mpr one_ne_zero) (.inr one_ne_zero)).2 hm hr).2
