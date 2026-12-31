/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.ExponentialReciprocal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Radius independence and the value at the puncture -/

open Complex Filter MathlibExt Metric Set
open scoped Real Topology

example {r : ℝ} (hr : 0 < r) : (∮ z in C(0, r), exp (1 / z)) = 2 * π * I := by
  have hf : DifferentiableOn ℂ (fun z : ℂ => exp (1 / z)) (univ \ {0}) := by
    simp only [one_div]
    exact (differentiableOn_id.fun_inv fun z (hz : z ∈ (univ : Set ℂ) \ {0}) => hz.2).cexp
  have h := residue_exp_one_div_zero
  rw [residue_eq_circleIntegral hf hr (subset_univ _), smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ two_pi_I_ne_zero, mul_one] at h
  exact h

example (w : ℂ) : residue (fun z => if z = 0 then w else exp (1 / z)) 0 = 1 := by
  refine Tendsto.limUnder_eq (residue_exponential_reciprocal.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [smul_eq_mul]
  congr 1
  exact circleIntegral.integral_congr (le_of_lt hr) fun z hz =>
    (ite_eq_right (ne_of_mem_sphere hz (ne_of_gt hr))).symm
