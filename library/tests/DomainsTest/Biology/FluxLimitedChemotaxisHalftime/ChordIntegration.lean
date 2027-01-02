/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.ChordIntegration
import Mathlib.Analysis.Calculus.Deriv.Mul

open MeasureTheory Filter Topology Set

-- Signed profiles allow positive and negative rates to cancel. The compact set may
-- have gaps, isolated points, or points accumulated from the right.
example {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {w : X → ℝ} (hw : Continuous w) (hi : Integrable w μ)
    (h : 0 ≤ ∫ x, w x ∂μ) {K : Set ℝ} (hc : IsCompact K) (hs : K ⊆ Icc 0 1)
    (ha : 0 ∈ K) (hb : 1 ∈ K) :
    (∫ x, (0 : ℝ) * w x ∂μ) ≤ ∫ x, (1 : ℝ) * w x ∂μ := by
  refine FluxLimitedChemotaxis.integral_le_of_chords (f := fun t x ↦ t * w x)
    (C := ∫ x, max (-w x) 0 ∂μ) hc hs ha hb (integral_nonneg fun _ ↦ le_max_right _ _)
    (fun x ↦ (continuous_id'.mul continuous_const).continuousOn)
    (fun t _ ↦ continuous_const.mul hw) (fun t _ ↦ hi.const_mul t) ?_ ?_
  · intro t _ _
    refine ⟨w, fun x ↦ ?_, hw, hi, h, le_rfl⟩
    simpa using ((hasDerivAt_id' t).mul_const (w x)).hasDerivWithinAt (s := Ioi t)
  · intro u _ v _ huv _
    constructor
    · rw [integral_const_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_right huv.le h
    have he x : max (u * w x - v * w x) 0 = (v - u) * max (-w x) 0 := by
      rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr huv.le), mul_zero]
      ring_nf
    simp_rw [he, integral_const_mul]
    exact (mul_comm _ _).le
