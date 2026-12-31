/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryAffineGeneration
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasBaseChange

/-!
# Transport of local generation along a chart isomorphism

An isomorphism of charts gives an equivalence between their slices and hence between their
module categories. This equivalence intertwines restriction and takes the restricted unit to
the restricted unit. Local generation can thus be checked using a literal spectrum chart.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas (affineChart affineIso)
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension (sheafRestrict)
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DerivedSum

universe u v w
attribute [local instance] HasDerivedCategory.standard
attribute [local instance high]
  MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.sums

section Ringed

variable {A : Type*} {B : Type*} [Category* A] [Category.{u} B]
    {J : GrothendieckTopology A} {K : GrothendieckTopology B}
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    {F : A ⥤ B} [F.IsContinuous J K]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) [IsIso φ]

/- The unit module of `S` is the pushforward of the unit module of `R`. -/
def pushUnit : SheafOfModules.unit S ≅ (SheafOfModules.pushforward φ).obj
    (SheafOfModules.unit R) := by
  let f := SheafOfModules.unitToPushforwardObjUnit φ
  have hφ : IsIso φ.hom := (sheafToPresheaf _ _).map_isIso φ
  have h (W : Aᵒᵖ) : IsIso (f.val.app W) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ConcreteCategory.bijective_of_isIso (φ.hom.app W)
  let e := PresheafOfModules.isoMk (fun W => asIso (f.val.app W))
    (fun ⦃_ _⦄ g => f.val.naturality g)
  have : IsIso ((SheafOfModules.forget _).map f) := inferInstanceAs (IsIso e.hom)
  have := isIso_of_reflects_iso f (SheafOfModules.forget _)
  exact asIso f

variable {V W : B} (e : V ≅ W)

/- Isomorphic objects have equivalent categories of modules on their slices. -/
def overEquivalence (R : Sheaf K RingCat.{u}) :
    SheafOfModules.{u} (R.over W) ≌ SheafOfModules.{u} (R.over V) := by
  have h : (Over.map e.hom).asEquivalence.functor.IsContinuous (K.over V) (K.over W) :=
    inferInstanceAs ((Over.map e.hom).IsContinuous (K.over V) (K.over W))
  have h' : (Over.map e.hom).asEquivalence.functor.IsCocontinuous (K.over V) (K.over W) :=
    inferInstanceAs ((Over.map e.hom).IsCocontinuous (K.over V) (K.over W))
  exact ringedEquiv (Over.map e.hom).asEquivalence (S := R.over V) (T := R.over W) (𝟙 (R.over V))

private def overRestriction (R : Sheaf K RingCat.{u}) :
    sheafRestrict R W ⋙ (overEquivalence e R).functor ≅ sheafRestrict R V := Iso.refl _

end Ringed

variable {D : ProperSpaceSituation.{u}} {T : FamilyTest D} {O : ∀ Z : Scheme.{u},
    EtaleStructureSource Z}
    [SourceTheory.{u}] {U V : EtaleChart (familySpace D T)} (C : ChartRestrictionSystem O)
    (e : U ≅ V)

/- Isomorphic charts have equivalent categories of étale modules. -/
def chartEquiv : EtaleModules O U.scheme ≌ EtaleModules O V.scheme :=
  ((sliceEquivalence (C.chart _ U)).symm.trans
    (overEquivalence e.symm (structureRing (familySpace D T)))).trans (sliceEquivalence
      (C.chart _ V))

private def chartAlong : chartModuleRestriction (C.chart _ U) ⋙ (chartEquiv C e).functor ≅
    chartModuleRestriction (C.chart _ V) := by
  let S := structureRing (familySpace D T)
  let F := sliceEquivalence (C.chart _ U)
  let G := sliceEquivalence (C.chart _ V)
  let H := overEquivalence e.symm S
  let r := sheafRestrict S U
  let i : chartModuleRestriction (C.chart _ U) ⋙ F.inverse ≅ r :=
    Functor.isoWhiskerRight (restrictIso (C.chart _ U)).symm F.inverse ≪≫
      Functor.associator r F.functor F.inverse ≪≫ Functor.isoWhiskerLeft r F.unitIso.symm ≪≫
        r.rightUnitor
  exact (Functor.associator _ (F.inverse ⋙ H.functor) G.functor).symm ≪≫
    Functor.isoWhiskerRight ((Functor.associator _ F.inverse H.functor).symm ≪≫
      Functor.isoWhiskerRight i H.functor ≪≫ overRestriction e.symm S) G.functor ≪≫
    restrictIso (C.chart _ V)

/- The structure module of the chart `U` is the restriction of the structure module. -/
def lineOn (U : EtaleChart (familySpace D T)) :
    line O U.scheme ≅ (chartModuleRestriction (C.chart _ U)).obj (SheafOfModules.unit
      (structureRing _)) := by
  let R := C.chart _ U
  have := R.continuous
  have := ring_iso R
  exact pushUnit R.ringMap

private def lineAlong : (chartEquiv C e).functor.obj (line O U.scheme) ≅ line O V.scheme :=
  (chartEquiv C e).functor.mapIso (lineOn C U) ≪≫ (chartAlong C e).app _ ≪≫ (lineOn C V).symm

/- The equivalence `chartEquiv C e` is additive. -/
private theorem equiv_additive : (chartEquiv C e).functor.Additive := by
  let F := (chartEquiv C e).functor
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

attribute [local instance] equiv_additive

private def derivedAlong (E : Derived (familySpace D T)) :
    (chartEquiv C e).functor.mapDerivedCategory.obj ((restrictTo C U).obj E) ≅
      (restrictTo C V).obj E := by
  let F := chartModuleRestriction (C.chart _ U)
  let G := chartModuleRestriction (C.chart _ V)
  let H := (chartEquiv C e).functor
  let K := DerivedCategory.Q.objPreimage E
  let i := DerivedCategory.Q.objObjPreimageIso E
  exact H.mapDerivedCategory.mapIso (F.mapDerivedCategory.mapIso i.symm ≪≫
    F.mapDerivedCategoryFactors.app K) ≪≫
    H.mapDerivedCategoryFactors.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≪≫
    DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex (chartAlong C e) (.up ℤ)).app K) ≪≫
    (G.mapDerivedCategoryFactors.app K).symm ≪≫ G.mapDerivedCategory.mapIso i

private def unitAlong : (chartEquiv C e).functor.mapDerivedCategory.obj (localUnit O U.scheme) ≅
    localUnit O V.scheme := by
  let H := (chartEquiv C e).functor
  exact H.mapDerivedCategoryFactors.app (structureIn O U.scheme 0) ≪≫
    DerivedCategory.Q.mapIso ((H.mapCochainComplexSingleFunctor 0).app (line O U.scheme) ≪≫
      (CochainComplex.singleFunctor _ 0).mapIso (lineAlong C e))

include e in
/- Generation by the structure module passes to an isomorphic chart `V`. -/
theorem along_generated {E : Derived (familySpace D T)}
    (h : Generated.{_, _, u} (localUnit O U.scheme) ((restrictTo C U).obj E)) :
    Generated.{_, _, u} (localUnit O V.scheme) ((restrictTo C V).obj E) := by
  let H := (chartEquiv C e).functor
  have hH (I : Type u) : PreservesColimitsOfShape (Discrete I) H.mapDerivedCategory :=
    preserves H (etale_sums O U.scheme I) (etale_sums O V.scheme I)
  have hu : Generated.{_, _, u} (localUnit O V.scheme) (H.mapDerivedCategory.obj
    (localUnit O U.scheme)) := by
    intro P _ _ _ _ hP
    exact P.prop_of_iso (unitAlong C e).symm (hP PUnit.unit)
  intro P _ _ _ _ hP
  exact P.prop_of_iso (derivedAlong C e E) (transport H.mapDerivedCategory h (fun _ => hu) P hP)

/- An object satisfying `LocalModules` is generated by the structure module on affine charts. -/
theorem on_affine (V : EtaleChart (familySpace D T)) [IsAffine V.scheme] {E : Derived
    (familySpace D T)}
    (h : LocalModules C E) : Generated.{_, _, u} (localUnit O V.scheme) ((restrictTo C V).obj E) :=
  along_generated C (affineIso V) (h (affineChart V))

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction
