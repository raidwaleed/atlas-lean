/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasGraphs
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryChartSupports
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryConservativeChart
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.AffineCovering
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OpenDomain

/-!
# Cutting down a complex to the image of a chart

Use the open condition that a test admits a map to the chart. A complex vanishes on this
open exactly when its actual chart restriction vanishes. In particular the open associated
to an epimorphic atlas gives the identity and that of an empty chart gives zero.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension (sheafRestrict)
open Restriction

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance high]
  MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.sums

variable {D : ProperSpaceSituation.{u}} {T : FamilyTest D}
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O) (U : EtaleChart (familySpace D T))

/- The derived functor cutting complexes down to the chart `U`. -/
abbrev restrictOpen := derived (domain U) (structureRing (familySpace D T))
/- The natural map from the cut-down complex to the complex. -/
abbrev openMap := counit (domain U) (structureRing (familySpace D T))

private theorem chart_iso (M : Modules (familySpace D T)) :
    IsIso ((chartModuleRestriction (C.chart _ U)).map (OpenCondition.into
      (domain U) (structureRing _) M)) := by
  let R := structureRing (familySpace D T)
  have h := slice_iso U R M
  exact (sliceEquivalence (C.chart _ U)).functor.map_isIso
    ((sheafRestrict R U).map (OpenCondition.into (domain U) R M))

private theorem open_iso {M N : Modules (familySpace D T)} (f : M ⟶ N)
    (h : IsIso ((chartModuleRestriction (C.chart _ U)).map f)) :
    IsIso ((extend (domain U) (structureRing _)).map f) := by
  apply of_slice
  let H := sheafRestrict (structureRing (familySpace D T)) U
  let G := (sliceEquivalence (C.chart _ U)).functor
  have h' : IsIso ((H ⋙ G).map f) :=
    IsIso.of_isIso_fac_right ((restrictIso (C.chart _ U)).hom.naturality f)
  have he : IsIso (G.map (H.map f)) := h'
  exact isIso_of_reflects_iso (H.map f) G

variable (E : Derived (familySpace D T))

/- The map `openMap U` becomes an isomorphism on the chart `U`. -/
theorem restrict_openMap : IsIso ((restrictTo C U).map ((openMap U).app E)) :=
  map_derived_toId _ (chartModuleRestriction (C.chart _ U)) (chart_iso C U) E

/- The object `E` is zero after cutting down to `U` iff its restriction to `U` is zero. -/
theorem restrictOpen_zero : IsZero ((restrictOpen U).obj E) ↔ IsZero ((restrictTo C U).obj E) := by
  constructor
  · intro h
    have := restrict_openMap C U E
    exact ((chartModuleRestriction (C.chart _ U)).mapDerivedCategory.map_isZero h).of_iso
      (asIso ((restrictTo C U).map ((openMap U).app E))).symm
  · exact lift_derived_zero (chartModuleRestriction (C.chart _ U)) (extend (domain U)
      (structureRing _))
      (fun {_ _} f => open_iso C U f) E

include C in
/- If `U.map` is an epimorphism, the map `openMap U` is an isomorphism. -/
theorem full_open (h : Epi U.map) : IsIso ((openMap U).app E) := by
  have hf := atlas_faithful h C
  have e (M : Modules (familySpace D T)) : IsIso (OpenCondition.into
    (domain U) (structureRing _) M) := by
    have := chart_iso C U M
    exact isIso_of_reflects_iso _ (chartModuleRestriction (C.chart _ U))
  have he : IsIso (toId (domain U) (structureRing (familySpace D T))) :=
    (NatTrans.isIso_iff_isIso_app _).mpr e
  let R := structureRing (familySpace D T)
  have h' := map_derived_toId (toId (domain U) R) (𝟭 _) (fun M => e M) E
  let i := Functor.mapDerivedCategoryIdIso (Modules (familySpace D T))
  exact IsIso.of_isIso_fac_left (i.hom.naturality ((openMap U).app E)).symm

omit [SourceTheory] in
private theorem empty_etale {S : Scheme.{u}} [IsEmpty S] (M : EtaleModules O S) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  have h : IsEmpty W.unop.left := ⟨fun x => isEmptyElim (show S from W.unop.hom x)⟩
  exact AffineCovering.empty_equal M W.unop h _ _

include C in
/- Cutting down to an empty chart gives zero. -/
theorem empty_open [IsEmpty U.scheme] : IsZero ((restrictOpen U).obj E) := by
  rw [restrictOpen_zero C]
  let K := DerivedCategory.Q.objPreimage E
  let a := (restrictTo C U).mapIso (DerivedCategory.Q.objObjPreimageIso E)
  refine IsZero.of_iso ?_ a.symm
  let F := chartModuleRestriction (C.chart _ U)
  let V := (F.mapHomologicalComplex (.up ℤ)).obj K
  have hv : IsZero V := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    exact fun i => (empty_etale (O := O) (S := U.scheme) (V.X i)).eq_of_src _ _
  exact (DerivedCategory.Q.map_isZero hv).of_iso (F.mapDerivedCategoryFactors.app K)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
