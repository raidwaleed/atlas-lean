/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HodgeFibreIdentification

/-! The inverse comparison on fixed families and their coarse images. -/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification CompactSupportBetti ProperBettiFunctoriality
open RelativeLambdaPullbackSystems AdmissibleRelativeLambdaFamilies FramedLambdaFamilyFunctor
open ProjectiveLineSystems BettiCharacteristicClasses GeneralLinearFrameSchemes
open HodgeModuliSchemes FixedParameterLambdaModuli
open WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

example (X : ComplexScheme) [IsComplexVariety X] (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] [IsNoetherian X.left] [IsIntegral X.left]
    (proj : ProjectiveSpace.IsProjective X) (x : scalarBase ⟶ X) (n : ℕ) (hn : 0 < n)
    (H : LineBundle X.left) (ample : IsAmpleLine H) (P : PullbackSystem X x n)
    (PC : PullbackCoherence X x n P) (V : UnitFibreComparison X x n P)
    [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
    (F : FibreTests X x n P V d H)
    (D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y))
    (Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f))
    (T : CharacteristicClassTheory D Q)
    (RP : ReindexingProofs X x n P V d H D Q T.toProjectiveBundleTheory F)
    (AP : ActionAdmissibility X x n P V d H D Q T.toProjectiveBundleTheory F)
    [FrameTheory 1] [ScalingParameterTheory] [FrameTheory n]
    (a : ℂ) (R : HodgeRepresentation X x n P V d H D Q T.toProjectiveBundleTheory F RP AP)
    (C : HodgeQuotient X x n P V d H D Q T.toProjectiveBundleTheory F RP AP R)
    (Rfix : FixedRepresentation X x n P V d H D Q T.toProjectiveBundleTheory F RP AP a)
    (Cfix : FixedQuotient X x n P V d H D Q T.toProjectiveBundleTheory F RP AP Rfix)
    (S : ComplexScheme) (f : S ⟶ Rfix.scheme) :
    let e := hodgeFibreIdentification X d proj x n hn H ample P PC V F D Q T RP AP a R C Rfix Cfix
    R.points S ((f ≫ e.framed.inv) ≫ fibreInclusion R.scheme R.parameter (complexParameterPoint a)) =
        forgetFixed X x n P V d H D Q T.toProjectiveBundleTheory F (Rfix.points S f) ∧
      e.framed.inv ≫ fibreQuotientMap X x n P V d H D Q T.toProjectiveBundleTheory F RP AP C a =
        Cfix.quotient X x n P V d H D Q T.toProjectiveBundleTheory F RP AP ≫ e.coarse.inv := by
  let e := hodgeFibreIdentification X d proj x n hn H ample P PC V F D Q T RP AP a R C Rfix Cfix
  constructor
  · simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      (e.class_normalization S (f ≫ e.framed.inv)).symm
  · apply (cancel_mono e.coarse.hom).mp
    rw [Category.assoc, e.quotient_square, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

#print axioms hodgeFibreIdentification
