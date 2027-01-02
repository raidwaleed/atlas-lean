/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianWithDrift

/-! # A zero diffusion matrix gives deterministic increments -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} [NeZero d]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianWithDrift B μ 0 P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, B t ω - B s ω = ((t : ℝ) - s) • μ := by
  have h := (isBrownianWithDrift_iff.mp hB).2.2.2 s t hst
  simp [multivariateGaussian, NNReal.coe_sub hst, Measure.map_const] at h
  exact h.ae_eq_of_dirac
