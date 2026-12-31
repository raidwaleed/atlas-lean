/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.AffinePrediction

open MathlibExt MeasureTheory ProbabilityTheory

/-- No positive variance is needed for the response: a constant is fitted by the intercept alone. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) (hVar : 0 < variance X P) (c : ℝ) (p : ℝ × ℝ) :
    IsMinOn (fun q : ℝ × ℝ => ∫ ω, (c - q.1 - q.2 * X ω) ^ 2 ∂P) Set.univ p ↔ p = (c, 0) := by
  obtain ⟨hmin, hu⟩ := population_affine_normal_equations P X (fun _ => c) hX (memLp_const c) hVar
  rw [hmin p]
  constructor
  · exact fun h => hu.unique h (by simp)
  · rintro rfl
    simp
