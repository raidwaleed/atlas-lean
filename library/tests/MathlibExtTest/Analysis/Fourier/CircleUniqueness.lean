/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CircleUniqueness

open MeasureTheory MathlibExt

local notation "𝕋" => AddCircle (2 * Real.pi)

-- An imaginary point mass gives the character value times i, without conjugation.
example (μ : ComplexMeasure 𝕋) [IsFiniteMeasure μ.variation] (a : 𝕋)
    (h : ∀ k : ℤ, ∫ᵛ x, fourier k x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      fourier k a * Complex.I) : μ = VectorMeasure.dirac a Complex.I := by
  apply complex_circle_integral_ext
  intro k
  rw [VectorMeasure.integral_dirac]
  exact h k

-- Vanishing of all the coefficients forces the zero measure.
example (μ : ComplexMeasure 𝕋) [IsFiniteMeasure μ.variation]
    (h : ∀ k : ℤ, ∫ᵛ x, fourier k x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0) : μ = 0 := by
  have : IsFiniteMeasure (0 : ComplexMeasure 𝕋).variation := by
    rw [VectorMeasure.variation_zero]
    infer_instance
  apply complex_circle_integral_ext
  intro k
  rw [VectorMeasure.integral_zero_vectorMeasure, h k]
