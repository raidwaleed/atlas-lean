/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import MathlibExt.MeasureTheory.Integral.RieszMarkovKakutani.Complex

/-!
# Fourier coefficients determine a finite complex measure on the circle
-/

open MeasureTheory MathlibExt.MeasureTheory

namespace MathlibExt

/-- Two complex Borel measures of finite total variation on `ℝ / (2πℤ)` are equal if
their integrals of the characters `x ↦ exp(i k x)` agree for every integer `k`. -/
public theorem complex_circle_integral_ext (μ ν : ComplexMeasure (AddCircle (2 * Real.pi)))
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ k : ℤ, ∫ᵛ x, fourier k x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      ∫ᵛ x, fourier k x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) : μ = ν := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let m : RegularComplexMeasure (AddCircle (2 * Real.pi)) :=
    ⟨μ, inferInstanceAs μ.variation.Regular⟩
  let n : RegularComplexMeasure (AddCircle (2 * Real.pi)) :=
    ⟨ν, inferInstanceAs ν.variation.Regular⟩
  suffices complexIntegralDual m = complexIntegralDual n from
    congrArg Subtype.val (complexIntegralDual_injective this)
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (span_fourier_closure_eq_top (T := 2 * Real.pi)))
  rintro _ ⟨k, rfl⟩
  rw [complexIntegralDual_apply, complexIntegralDual_apply]
  exact h k

end MathlibExt
