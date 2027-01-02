/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryFrameCoverage
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryConservativeChart
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.ModulePointEnough
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Recognizing bounded perfect inputs to the geometric frame

A perfect input on the base family has a lower bound computed on the affine atlas. Only a
bounded below injective resolution is therefore needed to realize it in the supplied small
model. The two augmentations and the pullback comparison then express the inverse image
as a retract of one of the tests.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint
open scoped Simplicial

universe u
attribute [local instance] HasDerivedCategory.standard

private theorem lower_bound {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] [F.Faithful] (K : CochainComplex A ℤ) (n : ℤ)
    (h : CochainComplex.IsGE ((F.mapHomologicalComplex (.up ℤ)).obj K) n) : K.IsGE n := by
  rw [CochainComplex.isGE_iff] at h ⊢
  intro i hi
  exact F.reflects_exact_of_faithful ((HomologicalComplex.shortComplexFunctor A (.up ℤ) i).obj K)
    (h i hi)

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (SB : ScalarLinearitySource B.ring (affineProperProjection D B)) (UL : CochainLiftModel B.ring)
    (T : SmallPerfectTestModel O L J C SB UL) (F : DGFrame B.ring (oppositeCategory T.category))
    (FB : NativeFramePerfectTests O L J C D B SB UL T F)

include C in
private theorem enough_on_family : EnoughInjectives (Modules (familySpace D B.test)) := by
  obtain ⟨S, f, hf, he⟩ := exists_atlas D B
  let U := spectrum S f hf
  let G := restrictChart C U
  have h : G.Faithful := atlas_faithful (U := U.chart) he C
  have h' : G.IsLeftAdjoint := Restriction.module_left_adjoint (C.chart _ U.chart)
  have : EnoughInjectives (EtaleModules O U.chart.scheme) := enough _
    (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' U.chart.scheme)
  exact EnoughInjectives.of_adjunction (Adjunction.ofIsLeftAdjoint G)

variable (E : Derived (familySpace D B.test)) (hE : IsSourcePerfect O L J C E)

include hE in
private theorem transport_perfect {E' : Derived (familySpace D B.test)} (e : E' ≅ E) :
    IsSourcePerfect O L J C E' := by
  intro W
  obtain ⟨P, ⟨i⟩⟩ := hE W
  exact ⟨P, ⟨(affineChartRestriction O L C W).mapIso e ≪≫ i⟩⟩

include hE in
private theorem perfect_lower : ∃ n : ℤ, E.IsGE n := by
  let K := DerivedCategory.Q.objPreimage E
  let i := DerivedCategory.Q.objObjPreimageIso E
  have hK := transport_perfect O L J C D B E hE i
  obtain ⟨S, f, hf, he⟩ := exists_atlas D B
  let U := spectrum S f hf
  let G := restrictChart C U
  have h : G.Faithful := atlas_faithful (U := U.chart) he C
  obtain ⟨P, ⟨e⟩⟩ := perfect_on_spectrum L C K J hK S f hf
  suffices h : (DerivedCategory.Q.obj K).IsGE P.lower from
    ⟨P.lower, DerivedCategory.TStructure.t.isGE_of_iso i P.lower⟩
  refine (DerivedCategory.isGE_Q_obj_iff _ _).mpr (lower_bound G K _ ?_)
  refine (DerivedCategory.isGE_Q_obj_iff _ _).mp ⟨associatedEtaleComplex (J S) P.complex, e, ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun i hi => (J S).functor.map_isZero (P.outside i (.inl hi))

include hE in
private theorem base_retract : ∃ i : F.diagram.obj ⦋0⦌,
    Nonempty (Retract E (DerivedCategory.Q.obj (FB.functor.obj (ULift.up (op i))))) := by
  have := enough_on_family O C D B
  obtain ⟨n, hn⟩ := perfect_lower O L J C D B E hE
  obtain ⟨K, hk, ⟨e⟩⟩ := bounded_injective E n
  have h := transport_perfect O L J C D B E hE e
  obtain ⟨i, ⟨r⟩⟩ := frame_retract O L J C D B SB UL T F FB ⟨K, hk, h⟩
  exact ⟨i, ⟨(Retract.ofIso e.symm).trans r⟩⟩

variable {A : SourceSpace.{u}} {f : A ⟶ familySpace D B.test} {Q : PullbackSystem.{u}}
    {π : A.sheaf ⟶ _root_.AlgebraicGeometry.EtaleSpacePresentations.represented.obj (Spec B.ring)}
    {SA : ScalarLinearitySource B.ring π}
    {R : RawPullbackDGSource Q f B.ring (affineProperProjection D B) π SB SA}
    (V : TestPullbackDGSource R (frameTestCategory UL F) FB.functor)

include hE in
/- The pullback of a perfect object is a retract of some `V.target` of the frame. -/
theorem pull_retract : ∃ i : F.diagram.obj ⦋0⦌,
    Nonempty (Retract ((pull Q f).obj E) (DerivedCategory.Q.obj (V.target.obj (ULift.up
      (op i))))) := by
  obtain ⟨i, ⟨r⟩⟩ := base_retract O L J C D B SB UL T F FB E hE
  exact ⟨i, ⟨(r.map (pull Q f)).trans (Retract.ofIso (testDerivedPullbackComparison V _))⟩⟩

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
