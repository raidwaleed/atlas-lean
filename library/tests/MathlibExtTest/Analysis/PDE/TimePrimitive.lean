/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.TimePrimitive

/-! # An upper barrier for a time primitive -/

open MeasureTheory Set
open MathlibExt.Analysis.PDE.TimePrimitive

-- Nonpositive work on the strict superlevel set prevents crossing the level.
example {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T k : ℝ} {u₀ : X → ℝ} {v u : ℝ → X → ℝ}
    (hT : 0 ≤ T) (h₀ : MemLp u₀ 2 μ) (hv : OnCylinder μ T v) (hu : OnCylinder μ T u)
    (hrep : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂μ, u t x = u₀ x + ∫ s in Ioc 0 t, v s x)
    (hb : ∀ᵐ x ∂μ, u₀ x ≤ k)
    (hw : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∫ x, v t x * max (u t x - k) 0 ∂μ) ≤ 0) :
    (∫ x, max (u₀ x + (∫ s in Ioc 0 T, v s x) - k) 0 ^ 2 ∂μ) = 0 := by
  have h := (clipped_increment hT h₀ hv hu hrep k).2 0 T le_rfl hT le_rfl
  have hz : (∫ x, max (u₀ x - k) 0 ^ 2 ∂μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hb] with x hx using by simp [max_eq_right (sub_nonpos.mpr hx)]
  have hn := integral_nonpos_of_ae hw
  simp only [Ioc_self, setIntegral_empty, add_zero, hz, sub_zero] at h
  exact le_antisymm (by linarith) (integral_nonneg fun _ => sq_nonneg _)
