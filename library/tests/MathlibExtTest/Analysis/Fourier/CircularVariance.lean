/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CircularVariance

/-! # Point masses and equality in the circular variance bound -/

open MeasureTheory Filter MathlibExt
open scoped Real Topology

local notation "Torus" => AddCircle (2 * π)

example (x : Torus) :
    (∫ t in (0 : ℝ)..2 * π, dist x (t : Torus) ^ 2) / (2 * π) = π ^ 2 / 3 := by
  simpa using (average_squared_distance_circle (Measure.dirac x)).2.2.2.1

example (μ : Measure Torus) [IsProbabilityMeasure μ]
    (hm : (⨅ c : ℝ, ∫ x, dist x (c : Torus) ^ 2 ∂μ) = π ^ 2 / 3) (k : ℤ) (hk : k ≠ 0) :
    (∫ x, fourier (-k) x ∂μ) = 0 := by
  have h := ((fourier_norm_le_circle_variance_deficit μ).2.2.2 k).2 hk
  rw [hm, sub_self, mul_zero] at h
  exact norm_le_zero_iff.mp h

-- A constant sequence attains the upper bound exactly when all continuous tests agree.
example (μ : Measure Torus) [IsProbabilityMeasure μ] :
    (⨅ c : ℝ, ∫ x, dist x (c : Torus) ^ 2 ∂μ) = π ^ 2 / 3 ↔
      ∀ f : C(Torus, ℂ), (∫ x, f x ∂μ) =
        (∫ t in (0 : ℝ)..2 * π, f (t : Torus)) / ((2 * π : ℝ) : ℂ) := by
  simpa only [tendsto_const_nhds_iff] using circular_variance_limit_iff_haar (fun _ => μ)
