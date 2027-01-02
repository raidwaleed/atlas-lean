/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryFamilyCharts

/-!
# The coefficient square on an affine source chart

Identify the two structural morphisms and their pullback square. The base
structural morphism is flat by the flatness hypothesis on the family. An
affine chart remains affine after coefficient change.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open scoped AlgebraicGeometry

universe u

variable (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D) (A : CommAlgCat.{u} B.ring)
    (U : EtaleChart (familySpace D B.test))

private theorem baseStructural : chartStructuralMap (affineProperProjection D B) U =
    structural U ≫ eqToHom B.scheme_eq := by
  apply represented.map_injective
  rw [Functor.map_comp, chartStructuralMap_normalized, structural, chartStructuralMap_normalized,
    Category.assoc]
  rfl

/- The structure map of the chart `U` to the base is flat. -/
theorem baseFlat : Flat (chartStructuralMap (affineProperProjection D B) U) := by
  rw [baseStructural]
  have : Flat (structural U) := D.flat B.test.scheme B.test.map U
  infer_instance

private theorem coefficientStructural : chartStructuralMap (coefficientProjection D B A)
    (chart (coefficientToBase D B A) U) = other (coefficientToBase D B A) U := by
  apply represented.map_injective
  rw [chartStructuralMap_normalized, coefficientProjection, affineProperProjection]
  have e : eqToHom (coefficientFamily D B A).scheme_eq = 𝟙 _ := rfl
  rw [e, CategoryTheory.Functor.map_id, Category.comp_id]
  exact (SpaceFamily.familySquare (coefficientToBase D B A)).flip.lift_snd _ _ _

/- The pulled-back chart is the base change of `U` along the coefficient map. -/
theorem coefficientSquare :
    IsPullback (projection (coefficientToBase D B A) U)
      (chartStructuralMap (coefficientProjection D B A) (chart (coefficientToBase D B A) U))
      (chartStructuralMap (affineProperProjection D B) U) (Spec.map
        (coefficientRingMap D B A)) := by
  rw [coefficientStructural, baseStructural]
  refine (IsPullback.of_hasPullback (structural U) (coefficientBaseMap D B A)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (eqToIso B.scheme_eq) ?_ ?_ ?_ ?_
  · simp [projection, coefficientToBase]
  · simp [other, coefficientToBase]
  · simp
  · simp [coefficientBaseMap]

/- The pullback of an affine chart along the coefficient map is affine. -/
theorem coefficientChartAffine [IsAffine U.scheme] :
    IsAffine (chart (coefficientToBase D B A) U).scheme :=
  IsAffine.of_isPullback (coefficientSquare D B A U)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
