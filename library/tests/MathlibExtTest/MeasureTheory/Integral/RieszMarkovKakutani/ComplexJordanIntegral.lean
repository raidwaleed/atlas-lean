/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.RieszMarkovKakutani.Complex

/-! # Tests for integration through the four Jordan parts -/

open MeasureTheory MathlibExt.MeasureTheory MathlibExt.MeasureTheory.Function
open MathlibExt.MeasureTheory.VectorMeasure

variable {X : Type*} [MeasurableSpace X]

-- Arbitrary Jordan pairs, with no topology or regularity hypothesis on the space.
example (s t : JordanDecomposition X) (f : BoundedMeasurableFunction X) :
    complexIntegral (s.toSignedMeasure.toComplexMeasure t.toSignedMeasure) f =
      (∫ x, f x ∂s.posPart) - (∫ x, f x ∂s.negPart) +
        Complex.I * (∫ x, f x ∂t.posPart) - Complex.I * (∫ x, f x ∂t.negPart) := by
  rw [complexIntegral_eq_jordan_parts, SignedMeasure.re_toComplexMeasure,
    SignedMeasure.im_toComplexMeasure, JordanDecomposition.toJordanDecomposition_toSignedMeasure,
    JordanDecomposition.toJordanDecomposition_toSignedMeasure]

-- A negative imaginary point mass contributes `-i f(x)`, even if singletons are not measurable.
example (x : X) (f : BoundedMeasurableFunction X) :
    let t : JordanDecomposition X := ⟨0, Measure.dirac x, Measure.MutuallySingular.zero_left⟩
    complexIntegral ((0 : SignedMeasure X).toComplexMeasure t.toSignedMeasure) f =
      -Complex.I * f x := by
  intro t
  rw [complexIntegral_eq_jordan_parts, SignedMeasure.re_toComplexMeasure,
    SignedMeasure.im_toComplexMeasure, SignedMeasure.toJordanDecomposition_zero,
    JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  simp [t, integral_dirac' _ x f.measurable.stronglyMeasurable]
