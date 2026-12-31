/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Complex.FourierDetermination

/-! # Recovering a complex measure from frequency data -/

open MeasureTheory MathlibExt.MeasureTheory.ComplexMeasure

-- Vanishing at every frequency forces the measure itself to vanish.
example (μ : ComplexMeasure ℝ) (h : ∀ ξ, fourierTransform μ ξ = 0) : μ = 0 := by
  apply fourierTransform_injective
  funext ξ
  rw [h]
  simp [fourierTransform]

-- Recover the point mass using the negative sign convention of the character.
example (μ : ComplexMeasure ℝ) (a : ℝ) (z : ℂ)
    (h : ∀ ξ : ℝ, fourierTransform μ ξ = Complex.exp (↑(-(ξ * a)) * Complex.I) * z) :
    μ = VectorMeasure.dirac a z := by
  apply fourierTransform_injective
  funext ξ
  rw [h]
  simp [fourierTransform]
