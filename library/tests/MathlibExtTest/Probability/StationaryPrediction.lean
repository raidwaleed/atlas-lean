/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StationaryPrediction

/-! # Tests for one-step innovations -/

open MeasureTheory StationaryPrediction
open scoped InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- A constant process is perfectly predictable even if its common observation is nonzero.
example (x : Lp ℝ 2 μ) (hx : (∫ ω, x ω ∂μ) = 0) (t : ℤ) :
    innovation (fun _ => x) t = 0 := by
  obtain ⟨-, -, -, -, -, -, h⟩ := existsUnique_shift_and_wandering (fun _ => x)
    (fun _ => hx) (fun _ _ _ _ _ => rfl) t
  exact (Submodule.span_singleton_eq_bot (R := ℝ)).mp
    (h (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, rfl⟩)))

-- The zero process has zero innovation at every integer time, including negative times.
example (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℤ) :
    innovation (fun _ => (0 : Lp ℂ 2 μ)) t = 0 := by
  have h := innovation_covariance_and_lags (fun _ => (0 : Lp ℂ 2 μ))
    (fun _ => integral_eq_zero_of_ae (Lp.coeFn_zero ℂ 2 μ)) (fun _ _ _ _ _ => rfl)
  refine h.2.2.1 ?_ t
  simp [innovation]

-- Lag three crosses time zero. Keep the innovation in the conjugate-linear slot.
example (X : ℤ → Lp ℂ 2 μ) (hm : ∀ t, (∫ ω, X t ω ∂μ) = 0)
    (h : ∀ t s t' s' : ℤ, t - s = t' - s' → ⟪X s, X t⟫_ℂ = ⟪X s', X t'⟫_ℂ) :
    ⟪innovation X (-2), X 1⟫_ℂ = ⟪innovation X (-4), X (-1)⟫_ℂ ∧
      ⟪innovation X 1, innovation X (-2)⟫_ℂ = 0 := by
  have facts := innovation_covariance_and_lags X hm h
  constructor
  · simpa only [show (1 : ℤ) - (3 : ℕ) = -2 by decide,
      show (-1 : ℤ) - (3 : ℕ) = -4 by decide] using facts.2.2.2.2.1 3 (-1) 1
  · simpa using facts.2.1 1 (-2)
