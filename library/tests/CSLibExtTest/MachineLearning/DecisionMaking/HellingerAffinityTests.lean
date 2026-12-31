/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.DecisionMaking.HellingerAffinity

/-!
# Tests for the affinity of two densities

The examples hold for a σ-finite reference law and measurable densities whose laws are probability
laws:

* the affinity of a density with itself is $1$; this example assumes one density with those
  properties;
* the affinity of two densities is at most $1$; this example assumes two densities with those
  properties;
* the Lebesgue integral of the square root of the product of a density with itself is $1$; this
  example assumes one density with those properties.
-/

namespace Cslib.MachineLearning.DecisionMaking.HellingerAffinityTest

open MeasureTheory MathlibExt.Probability.HellingerDistance Cslib.MachineLearning.DecisionMaking
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω]

/-- The affinity of a density with itself is $1$. The example assumes a σ-finite law and a
measurable density whose law is a probability law. -/
example {ρ : Measure Ω} [SigmaFinite ρ] {f : Ω → ℝ≥0∞} (hf : Measurable f)
    [IsProbabilityMeasure (ρ.withDensity f)] :
    ∫ x, √((f x).toReal) * √((f x).toReal) ∂ρ = 1 := by
  rw [integral_sqrt_mul_eq_one_sub_sq hf hf, hellingerDist_self]
  ring

/-- The affinity of two densities is at most $1$. The example assumes a σ-finite law and two
measurable densities whose laws are probability laws. -/
example {ρ : Measure Ω} [SigmaFinite ρ] {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (ρ.withDensity f)] [IsProbabilityMeasure (ρ.withDensity g)] :
    ∫ x, √((f x).toReal) * √((g x).toReal) ∂ρ ≤ 1 := by
  rw [integral_sqrt_mul_eq_one_sub_sq hf hg]
  have := sq_nonneg (hellingerDist (ρ.withDensity f) (ρ.withDensity g))
  linarith

/-- The Lebesgue integral of the square root of the product of a density with itself is $1$. The
example assumes a σ-finite law and a measurable density whose law is a probability law. -/
example {ρ : Measure Ω} [SigmaFinite ρ] {f : Ω → ℝ≥0∞} (hf : Measurable f)
    [IsProbabilityMeasure (ρ.withDensity f)] : ∫⁻ x, (f x * f x) ^ (1 / 2 : ℝ) ∂ρ = 1 := by
  rw [lintegral_sqrt_mul_eq_ofReal hf hf, hellingerDist_self]
  simp

end Cslib.MachineLearning.DecisionMaking.HellingerAffinityTest
