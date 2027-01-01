/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryFamilyCharts
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SliceInjectives
import MathlibExt.AlgebraicGeometry.EtaleChartTopology

/-!
# Restriction to small étale charts

A small étale chart as a slice, restriction and direct image along it, and base change.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Restriction to a chart preserves colimits

The right adjoint of the prescribed reindexing functor is given on objects by taking the
fibre product with the chart. Covers lift along reindexing, and the ring map is pointwise an
isomorphism. This makes restriction of modules a left adjoint as well as an exact functor.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations

universe u

variable {X : SourceSpace.{u}} {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    [SiteSource X] {U : EtaleChart X} (R : ChartRestrictionSource O U)

/- The isomorphism from the source of `V` to the scheme of its reindexed chart. -/
abbrev up (V : U.scheme.Etale) : V.left ⟶ (R.reindex.obj V).scheme :=
  eqToHom (R.scheme_eq V).symm

/- The isomorphism from the scheme of the reindexed chart of `V` to the source of `V`. -/
abbrev down (V : U.scheme.Etale) : (R.reindex.obj V).scheme ⟶ V.left :=
  eqToHom (R.scheme_eq V)

/- The map `up R V` followed by `down R V` is the identity. -/
@[reassoc (attr := simp)]
theorem up_down (V : U.scheme.Etale) : up R V ≫ down R V = 𝟙 _ := by simp [up, down]

/- The map `down R V` followed by `up R V` is the identity. -/
@[reassoc (attr := simp)]
theorem down_up (V : U.scheme.Etale) : down R V ≫ up R V = 𝟙 _ := by simp [up, down]

/- The map `up R V` commutes with the maps to the space. -/
theorem up_map (V : U.scheme.Etale) :
    represented.map (up R V) ≫ (R.reindex.obj V).map = represented.map V.hom ≫ U.map := by
  suffices ∀ {Y Y' : Scheme.{u}} (e : Y = Y') (a : represented.obj Y ⟶ X.sheaf)
      (b : represented.obj Y' ⟶ X.sheaf), HEq a b → represented.map (eqToHom e.symm) ≫ a = b from
    this (R.scheme_eq V) _ _ (R.object_map V)
  intro Y Y' e a b h
  subst Y'
  simp [eq_of_heq h]

/- On schemes, `R.reindex.map a` is `a`, conjugated by `down` and `up`. -/
theorem reindex_left {V W : U.scheme.Etale} (a : V ⟶ W) :
    (R.reindex.map a).schemeMap = down R V ≫ a.left ≫ up R W := by
  suffices ∀ {A B C D : Scheme.{u}} (e : A = C) (d : B = D) (f : A ⟶ B) (g : C ⟶ D),
      HEq f g → f = eqToHom e ≫ g ≫ eqToHom d.symm from
    this (R.scheme_eq V) (R.scheme_eq W) _ _ (R.map_eq V W a)
  intro A B C D e d f g h
  subst C D
  simp [eq_of_heq h]

omit [SiteSource X] in
/- The fibre product of `W` and `U` exists, with étale second projection. -/
theorem fiber (W : EtaleChart X) : ∃ P : SchemeFibreModel W.map U.map, Etale P.snd :=
  W.etale _ U.map

/- The fibre product of `W` with `U`, as an étale scheme over `U`. -/
def target (W : EtaleChart X) : U.scheme.Etale :=
  MorphismProperty.Over.mk ⊤ (fiber (U := U) W).choose.snd (fiber W).choose_spec

variable (V : U.scheme.Etale) (W : EtaleChart X)

/- The map to `target W` given by a map of charts from the reindexed chart of `V` to `W`. -/
def across (g : R.reindex.obj V ⟶ W) : V ⟶ target (U := U) W := by
  let P := (fiber (U := U) W).choose
  have he : represented.map (up R V ≫ g.schemeMap) ≫ W.map = represented.map V.hom ≫ U.map := by
    rw [Functor.map_comp, Category.assoc, g.commutes, up_map]
  exact MorphismProperty.Over.homMk (P.lift _ _ he) (P.lift_snd _ _ he)

private theorem across_fst (g : R.reindex.obj V ⟶ W) :
    (across R V W g).left ≫ (fiber (U := U) W).choose.fst = up R V ≫ g.schemeMap :=
  (fiber (U := U) W).choose.lift_fst _ _ _

/- The map of charts given by a map to `target W`. -/
def back (a : V ⟶ target (U := U) W) : R.reindex.obj V ⟶ W := by
  let P := (fiber (U := U) W).choose
  refine ⟨down R V ≫ a.left ≫ P.fst, ?_⟩
  have h : a.left ≫ P.snd = V.hom := MorphismProperty.Over.w a
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, P.commutes,
    ← Category.assoc (represented.map a.left), ← Functor.map_comp, h, ← up_map R V,
    ← Category.assoc, ← Functor.map_comp, down_up, CategoryTheory.Functor.map_id, Category.id_comp]

/- Maps from the reindexed chart of `V` to `W` are maps from `V` to `target W`. -/
def equiv : (R.reindex.obj V ⟶ W) ≃ (V ⟶ target (U := U) W) where
  toFun := across R V W
  invFun := back R V W
  left_inv g := by
    apply ChartHom.ext
    change down R V ≫ (across R V W g).left ≫ (fiber (U := U) W).choose.fst = _
    rw [across_fst, down_up_assoc]
  right_inv a := by
    let P := (fiber (U := U) W).choose
    apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
    change (across R V W (back R V W a)).left = a.left
    apply P.hom_ext
    · rw [across_fst]
      change up R V ≫ down R V ≫ a.left ≫ P.fst = _
      rw [up_down_assoc]
    · exact (MorphismProperty.Over.w (across R V W (back R V W a))).trans
        (MorphismProperty.Over.w a).symm

/- The bijection `equiv R` is natural in the étale scheme `V`. -/
theorem equiv_natural (V' V : U.scheme.Etale) (W : EtaleChart X) (a : V' ⟶ V)
    (g : R.reindex.obj V ⟶ W) : equiv R V' W (R.reindex.map a ≫ g) = a ≫ equiv R V W g := by
  apply (equiv R V' W).symm.injective
  rw [Equiv.symm_apply_apply]
  apply ChartHom.ext
  change (R.reindex.map a).schemeMap ≫ g.schemeMap =
    down R V' ≫ (a.left ≫ (across R V W g).left) ≫ (fiber (U := U) W).choose.fst
  rw [Category.assoc a.left, across_fst, reindex_left, Category.assoc, Category.assoc]

/- The functor taking a chart to its fibre product with `U`. -/
def fiberFunctor : EtaleChart X ⥤ U.scheme.Etale :=
  Adjunction.rightAdjointOfEquiv (F := R.reindex) (G_obj := target) (equiv R) (equiv_natural R)

/- Reindexing is left adjoint to `fiberFunctor R`. -/
def siteAdj : R.reindex ⊣ fiberFunctor R :=
  Adjunction.adjunctionOfEquivRight (F := R.reindex) (G_obj := target) (equiv R) (equiv_natural R)

private theorem siteAdj_homEquiv : (siteAdj R).homEquiv V W = equiv R V W := by
  unfold siteAdj Adjunction.adjunctionOfEquivRight
  rw [Adjunction.mkOfHomEquiv_homEquiv]

/- The counit of `siteAdj R` at `W` is `back` of the identity. -/
theorem siteAdj_counit : (siteAdj R).counit.app W = back R (target (U := U) W) W (𝟙 _) := by
  rw [← Adjunction.homEquiv_symm_id, siteAdj_homEquiv]
  rfl

private theorem reindex_left_adjoint : R.reindex.IsLeftAdjoint := (siteAdj R).isLeftAdjoint

/- The functor `R.reindex` is isomorphic to composition with the chart `U`. -/
private def reindexIso : R.reindex ≅ U.reindex :=
  NatIso.ofComponents (fun V =>
    { hom := ⟨down R V, by
        change represented.map (down R V) ≫ represented.map V.hom ≫ U.map = _
        rw [← up_map R V, ← Category.assoc, ← Functor.map_comp, down_up,
          CategoryTheory.Functor.map_id, Category.id_comp]⟩
      inv := ⟨up R V, up_map R V⟩
      hom_inv_id := ChartHom.ext (down_up R V)
      inv_hom_id := ChartHom.ext (up_down R V) }) fun {V W} a => ChartHom.ext (by
    change (R.reindex.map a).schemeMap ≫ down R W = down R V ≫ a.left
    rw [reindex_left, Category.assoc, Category.assoc, up_down, Category.comp_id])

/- The functor `R.reindex` is cocontinuous for the small étale topologies. -/
theorem reindex_cocontinuous : R.reindex.IsCocontinuous U.scheme.smallEtaleTopology
    (smallEtaleTopology X) :=
  Functor.IsCocontinuous.of_iso (reindexIso R).symm

/- The ring map `R.ringMap` is an isomorphism. -/
theorem ring_iso : letI := R.continuous; IsIso R.ringMap := by
  let h := R.continuous
  have he (V : U.scheme.Etaleᵒᵖ) : IsIso (R.ringMap.hom.app V) := by
    rw [show R.ringMap.hom.app V = _ from R.ringMap_eq V.unop]
    infer_instance
  have : IsIso ((sheafToPresheaf _ _).map R.ringMap) :=
    show IsIso R.ringMap.hom from NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso R.ringMap (sheafToPresheaf _ _)

/- Restriction of modules to the chart is a left adjoint. -/
theorem module_left_adjoint : (chartModuleRestriction R).IsLeftAdjoint := by
  let h := R.continuous
  have h₁ := reindex_left_adjoint R
  have h₂ := reindex_cocontinuous R
  have h₃ := ring_iso R
  exact SheafOfModules.isLeftAdjoint_pushforward_of_isIso R.ringMap

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Base change commutes with chart reindexing

Restricting to a chart and then changing the family gives the same chart as changing the
family and restricting along the induced scheme projection. The isomorphism is specified on
both scheme projections.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies

universe u

variable {D : ProperSpaceSituation.{u}} {T' T : FamilyTest D} (f : T' ⟶ T)
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    {U W : EtaleChart (familySpace D T)} (R : ChartRestrictionSource O U)
    (R' : ChartRestrictionSource O (chart f U))

omit [SourceTheory] in
private theorem change_square (a : W ⟶ U) : IsPullback (projection f W) (map f a).schemeMap
    a.schemeMap (projection f U) := by
  have he : a.schemeMap ≫ structural U = structural W := by
    apply represented.map_injective
    rw [Functor.map_comp, structural, structural, chartStructuralMap_normalized,
      chartStructuralMap_normalized, ← Category.assoc, a.commutes]
  have hother (Y : EtaleChart (familySpace D T)) :
      (chart f Y).map ≫ familyProjection D T' = represented.map (other f Y) :=
    (SpaceFamily.familySquare f).flip.lift_snd _ _ _
  have e : (map f a).schemeMap ≫ other f U = other f W := by
    apply represented.map_injective
    rw [Functor.map_comp, ← hother, ← Category.assoc, ChartHom.commutes, hother]
  refine IsPullback.of_bot ?_ (map_projection f a).symm (IsPullback.of_hasPullback
    (structural U) f.schemeMap)
  rw [he, show (map f a).schemeMap ≫ pullback.snd (structural U) f.schemeMap = other f W from e]
  exact IsPullback.of_hasPullback _ _

variable (V : U.scheme.Etale)

/- The structure map of `V`, as a map of charts to `U`. -/
def toChart : R.reindex.obj V ⟶ U where
  schemeMap := down R V ≫ V.hom
  commutes := by
    rw [Functor.map_comp, Category.assoc, ← up_map R V, ← Category.assoc, ← Functor.map_comp,
      down_up, CategoryTheory.Functor.map_id, Category.id_comp]

/- The structure maps `toChart` are natural in `V`. -/
theorem toChart_natural {V W : U.scheme.Etale} (a : V ⟶ W) :
    R.reindex.map a ≫ toChart R W = toChart R V := by
  apply ChartHom.ext
  change (R.reindex.map a).schemeMap ≫ down R W ≫ W.hom = down R V ≫ V.hom
  rw [reindex_left, Category.assoc, Category.assoc, up_down_assoc, MorphismProperty.Over.w]

/- The pulled-back chart of `V` is the base change of `V` along the projection to `U`. -/
theorem scheme_square : IsPullback (projection f (R.reindex.obj V) ≫ down R V)
    (map f (toChart R V)).schemeMap V.hom (projection f U) := by
  refine (change_square f (toChart R V)).of_iso (Iso.refl _) (eqToIso (R.scheme_eq V))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp [toChart, down]

/- Base change of étale schemes along the projection of the pulled-back chart. -/
abbrev etaleChange := etaleBaseChange (projection f U)

/- The base change of the reindexed chart of `V` is the reindexed base change of `V`. -/
def changeIso : chart f (R.reindex.obj V) ≅ R'.reindex.obj ((etaleChange (U := U) f).obj V) := by
  let h := scheme_square f R V
  let L := (etaleChange (U := U) f).obj V
  let e : (chart f (R.reindex.obj V)).scheme ≅ (R'.reindex.obj L).scheme :=
    h.isoPullback ≪≫ (eqToIso (R'.scheme_eq L)).symm
  have he : represented.map e.hom ≫ (R'.reindex.obj L).map = (chart f (R.reindex.obj V)).map := by
    change represented.map (h.isoPullback.hom ≫ up R' L) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, up_map, ← Category.assoc, ← Functor.map_comp]
    have e' : h.isoPullback.hom ≫ L.hom = (map f (toChart R V)).schemeMap :=
      h.isoPullback_hom_snd
    rw [e']
    exact (map f (toChart R V)).commutes
  refine ⟨⟨e.hom, he⟩, ⟨e.inv, ?_⟩, ChartHom.ext e.hom_inv_id, ChartHom.ext e.inv_hom_id⟩
  rw [← he, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

@[reassoc]
private theorem changeIso_down :
    (changeIso f R R' V).hom.schemeMap ≫ down R' ((etaleChange f).obj V) =
    (scheme_square f R V).isoPullback.hom := by
  let L := (etaleChange (U := U) f).obj V
  change ((scheme_square f R V).isoPullback.hom ≫ up R' L) ≫ down R' L = _
  erw [Category.assoc, up_down, Category.comp_id]

omit [SourceTheory] in
private theorem etaleChange_fst {V W : U.scheme.Etale} (a : V ⟶ W) :
    ((etaleChange (U := U) f).map a).left ≫ pullback.fst W.hom (projection f U) =
      pullback.fst V.hom (projection f U) ≫ a.left := by
  exact pullback.lift_fst _ _ _

/- The isomorphisms `changeIso` are natural in `V`. -/
theorem change_natural {V W : U.scheme.Etale} (a : V ⟶ W) :
    map f (R.reindex.map a) ≫ (changeIso f R R' W).hom =
      (changeIso f R R' V).hom ≫ R'.reindex.map ((etaleChange (U := U) f).map a) := by
  apply ChartHom.ext
  let e := etaleChange (U := U) f
  change (map f (R.reindex.map a)).schemeMap ≫ (changeIso f R R' W).hom.schemeMap =
    (changeIso f R R' V).hom.schemeMap ≫ (R'.reindex.map (e.map a)).schemeMap
  have hm : Mono (down R' (e.obj W)) := by unfold down; infer_instance
  rw [← cancel_mono (down R' (e.obj W)), Category.assoc, changeIso_down, reindex_left R',
    Category.assoc, Category.assoc, Category.assoc, up_down, Category.comp_id,
    ← Category.assoc (changeIso f R R' V).hom.schemeMap, changeIso_down]
  apply pullback.hom_ext
  · erw [Category.assoc, Category.assoc, etaleChange_fst, IsPullback.isoPullback_hom_fst,
      IsPullback.isoPullback_hom_fst_assoc, map_projection_assoc, reindex_left, Category.assoc,
      Category.assoc, Category.assoc, up_down, Category.comp_id]
  · have he := MorphismProperty.Over.w (e.map a)
    change (e.map a).left ≫ pullback.snd W.hom (projection f U) =
      pullback.snd V.hom (projection f U) at he
    erw [Category.assoc, IsPullback.isoPullback_hom_snd, Category.assoc, he,
      IsPullback.isoPullback_hom_snd]
    have h := (baseChange f).congr_map (toChart_natural R a)
    rw [Functor.map_comp] at h
    exact congrArg (fun g => g.schemeMap) h

/- The isomorphisms `changeIso f R R'`, as a natural isomorphism. -/
def change : R.reindex ⋙ baseChange f ≅ etaleChange (U := U) f ⋙ R'.reindex :=
  NatIso.ofComponents (changeIso f R R') (fun a => change_natural f R R' a)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## The small étale site of a chart as a slice

An arrow to a chart is an étale morphism of schemes. Conversely every such morphism gives a
chart over the fixed chart. The reindexing specified by the restriction source induces this
equivalence, and it both preserves and lifts covering sieves.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

universe u

open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies

variable {D : ProperSpaceSituation.{u}} {T : FamilyTest D} {O : ∀ S : Scheme.{u},
    EtaleStructureSource S}
    [SourceTheory.{u}] {U : EtaleChart (familySpace D T)} (R : ChartRestrictionSource O U)

/- The functor from étale schemes over the chart to the slice over `U`. -/
def slice : U.scheme.Etale ⥤ Over U where
  obj V := Over.mk (toChart R V)
  map f := Over.homMk (R.reindex.map f) (toChart_natural R f)
  map_id V := by ext1; exact R.reindex.map_id V
  map_comp f g := by ext1; exact R.reindex.map_comp f g

private instance slice_faithful : (slice R).Faithful where
  map_injective {V W} f g h := by
    apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
    have e : (R.reindex.map f).schemeMap = (R.reindex.map g).schemeMap :=
      congrArg (fun a => a.left.schemeMap) h
    rw [reindex_left, reindex_left, cancel_epi, cancel_mono] at e
    exact e

private instance slice_full : (slice R).Full where
  map_surjective {V W} a := by
    let b := up R V ≫ a.left.schemeMap ≫ down R W
    have e : b ≫ W.hom = V.hom := by
      have h := congrArg (fun f => f.schemeMap) (Over.w a)
      change a.left.schemeMap ≫ down R W ≫ W.hom = down R V ≫ V.hom at h
      unfold b
      rw [Category.assoc, Category.assoc, h, up_down_assoc]
    let g : V ⟶ W := MorphismProperty.Over.homMk b e
    refine ⟨g, ?_⟩
    ext1
    apply ChartHom.ext
    change (R.reindex.map g).schemeMap = a.left.schemeMap
    rw [reindex_left]
    change down R V ≫ (up R V ≫ a.left.schemeMap ≫ down R W) ≫ up R W = _
    erw [Category.assoc (up R V), Category.assoc, down_up, Category.comp_id, down_up_assoc]

/- The slice functor of the chart is essentially surjective. -/
instance slice_surjective : (slice R).EssSurj where
  mem_essImage W := by
    have he := ChartHom.etale W.hom
    let V : U.scheme.Etale := Scheme.Etale.mk W.hom.schemeMap
    have hv : represented.map (up R V) ≫ (R.reindex.obj V).map = W.left.map :=
      (up_map R V).trans W.hom.commutes
    let i : R.reindex.obj V ≅ W.left :=
      { hom := ⟨down R V, by
          rw [← hv, ← Category.assoc, ← Functor.map_comp, down_up, CategoryTheory.Functor.map_id,
            Category.id_comp]⟩
        inv := ⟨up R V, hv⟩
        hom_inv_id := ChartHom.ext (down_up R V)
        inv_hom_id := ChartHom.ext (up_down R V) }
    exact ⟨V, ⟨Over.isoMk i (ChartHom.ext rfl)⟩⟩

/- The slice functor of the chart is an equivalence. -/
instance slice_equiv : (slice R).IsEquivalence where

/- The slice functor of the chart is continuous. -/
theorem slice_continuous : (slice R).IsContinuous U.scheme.smallEtaleTopology
    ((smallEtaleTopology (familySpace D T)).over U) := by
  rw [Functor.isContinuous_iff_coverPreserving]
  constructor
  intro V S hS
  change (S.functorPushforward (slice R)).functorPushforward (Over.forget U) ∈
    smallEtaleTopology (familySpace D T) (R.reindex.obj V)
  rw [← Sieve.functorPushforward_comp]
  have := R.continuous
  exact (CoverPreserving.of_isContinuous R.reindex _ _).cover_preserve hS

/- The slice functor of the chart is cocontinuous. -/
theorem slice_cocontinuous : (slice R).IsCocontinuous U.scheme.smallEtaleTopology
    ((smallEtaleTopology (familySpace D T)).over U) where
  cover_lift {V S} hS := by
    have h' : (Sieve.overEquiv ((slice R).obj V)) S ∈ smallEtaleTopology (familySpace D T)
      (R.reindex.obj V) := hS
    have h := (reindex_cocontinuous R).cover_lift h'
    refine U.scheme.smallEtaleTopology.superset_covering ?_ h
    intro W a ha
    change S ((slice R).map a)
    have he := (Sieve.overEquiv ((slice R).obj V)).symm_apply_apply S
    rw [← he]
    exact ha

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## K-injectives restrict to the small étale chart

Identify restriction with passage to the slice followed by an equivalence. Its left adjoint
preserves monomorphisms by the explicit sum formula on the slice, so restriction preserves
K-injectivity for unbounded complexes.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction

universe u v w

section Equivalence

variable {A : Type v} {B : Type w} [Category* A] [Category* B]
    {J : GrothendieckTopology A} {K : GrothendieckTopology B}
    (e : A ≌ B) [e.functor.IsContinuous J K] [e.functor.IsCocontinuous J K]
    {S : Sheaf J RingCat.{u}} {T : Sheaf K RingCat.{u}}
    (φ : S ⟶ (e.functor.sheafPushforwardContinuous RingCat.{u} J K).obj T) [IsIso φ]

/- Modules over isomorphic rings on equivalent sites are equivalent. -/
def ringedEquiv : SheafOfModules.{u} T ≌ SheafOfModules.{u} S := by
  letI := e.toAdjunction.isContinuous_of_isCocontinuous J K
  let H := e.toAdjunction.sheafPushforwardContinuous (E := RingCat.{u}) J K
  let ψ := H.homEquiv _ _ (inv φ)
  refine SheafOfModules.pushforwardPushforwardEquivalence e φ ψ ?_ ?_
  · have h : ψ ≫ (e.inverse.sheafPushforwardContinuous RingCat.{u} K J).map φ = H.unit.app T := by
      unfold ψ
      rw [← Adjunction.homEquiv_naturality_right, IsIso.inv_hom_id, Adjunction.homEquiv_id]
    ext1
    refine NatTrans.ext (funext fun U => ?_)
    exact (Category.id_comp _).trans (congrArg (fun t => t.hom.app U) h.symm)
  · have h : φ ≫ (H.homEquiv _ _).symm ψ = 𝟙 _ := by
      unfold ψ
      rw [Equiv.symm_apply_apply, IsIso.hom_inv_id]
    rw [Adjunction.homEquiv_symm_apply] at h
    ext1
    refine NatTrans.ext (funext fun U => ?_)
    exact (Category.assoc _ _ _).trans (congrArg (fun t => t.hom.app U) h)

end Equivalence

variable {D : ProperSpaceSituation.{u}} {T : FamilyTest D}
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    {U : EtaleChart (familySpace D T)} (R : ChartRestrictionSource O U)

/- The structure ring of the space, restricted to the slice over `U`. -/
abbrev sliceRing := (structureRing (familySpace D T)).over U

/- The map from the étale structure ring of the chart to that of the slice. -/
def sliceRingMap : letI := slice_continuous R
    etaleStructureRing O U.scheme ⟶ ((slice R).sheafPushforwardContinuous RingCat.{u}
      U.scheme.smallEtaleTopology ((smallEtaleTopology (familySpace D T)).over U)).obj
        (sliceRing (U := U)) := ⟨R.ringMap.hom⟩

/- The ring map `sliceRingMap R` is an isomorphism. -/
theorem sliceRingMap_iso : letI := slice_continuous R
    IsIso (sliceRingMap R) := by
  let cont := R.continuous
  let cont' := slice_continuous R
  have h := ring_iso R
  let F := sheafToPresheaf U.scheme.smallEtaleTopology RingCat.{u}
  have : IsIso (F.map (sliceRingMap R)) := F.map_isIso R.ringMap
  exact isIso_of_reflects_iso _ F

/- Modules on the slice over `U` are étale modules on the chart `U`. -/
def sliceEquivalence : SheafOfModules.{u} (sliceRing (U := U)) ≌ EtaleModules O U.scheme := by
  letI := slice_continuous R
  letI := slice_cocontinuous R
  letI := sliceRingMap_iso R
  letI hcont : (slice R).asEquivalence.functor.IsContinuous U.scheme.smallEtaleTopology
      ((smallEtaleTopology (familySpace D T)).over U) := slice_continuous R
  letI hcocont : (slice R).asEquivalence.functor.IsCocontinuous U.scheme.smallEtaleTopology
      ((smallEtaleTopology (familySpace D T)).over U) := slice_cocontinuous R
  exact ringedEquiv (slice R).asEquivalence (sliceRingMap R)

/- Restriction to the slice, followed by the equivalence, is restriction to the chart. -/
def restrictIso : sheafRestrict (structureRing (familySpace D T)) U ⋙
    (sliceEquivalence R).functor ≅ chartModuleRestriction R := Iso.refl _

/- Extension of étale modules from the chart `U` to the whole space. -/
def extendChart := (sliceEquivalence R).inverse ⋙ sheafExtend (structureRing (familySpace D T)) U

/- Extension from the chart `U` is left adjoint to restriction. -/
def extendAdj : extendChart R ⊣ chartModuleRestriction R :=
  (((sliceEquivalence R).symm.toAdjunction).comp (sheafAdj (structureRing
    (familySpace D T)) U)).ofNatIsoRight
    (restrictIso R)

/- The functor `extendChart R` preserves monomorphisms. -/
theorem extendChart_mono : (extendChart R).PreservesMonomorphisms := by
  constructor
  intro M N g hg
  have h : Mono ((sliceEquivalence R).inverse.map g) := inferInstance
  exact (sheafExtend (structureRing (familySpace D T)) U).map_mono
    ((sliceEquivalence R).inverse.map g)

/- Restriction to the chart preserves K-injective complexes. -/
theorem restrict_injective (Y : CochainComplex (Modules (familySpace D T)) ℤ)
    [CochainComplex.IsKInjective Y] :
    CochainComplex.IsKInjective (applied (chartModuleRestriction R) Y) := by
  have h := extendChart_mono R
  exact kInjective_of_mono (extendAdj R)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Direct image on a source chart

The direct image of an ordinary family map restricts to pushforward along the projection
of the changed chart. This comparison is on modules, before passing to the derived category.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies

universe u

variable {D : ProperSpaceSituation.{u}} {T' T : FamilyTest D} (f : T' ⟶ T)
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O) {U : EtaleChart (familySpace D T)}
    (R : ChartRestrictionSource O U) (R' : ChartRestrictionSource O (chart f U))
    (L : EtaleRingedMapSource O (projection f U))

private theorem change_fst (V : U.scheme.Etale) :
    (changeIso f R R' V).hom.schemeMap ≫ down R' ((etaleChange (U := U) f).obj V) ≫
      pullback.fst V.hom (projection f U) = projection f (R.reindex.obj V) ≫ down R V := by
  rw [← Category.assoc, changeIso_down, IsPullback.isoPullback_hom_fst]

/- Pushforward of étale modules along the ringed map `H`. -/
abbrev pushScheme {X Y : Scheme.{u}} {g : X ⟶ Y} (H : EtaleRingedMapSource O g) :
    EtaleModules O X ⥤ EtaleModules O Y :=
  letI := H.continuous
  SheafOfModules.pushforward H.ringMap

/- Pullback of étale modules along `H` is left adjoint to pushforward. -/
def etaleAdj {X Y : Scheme.{u}} {g : X ⟶ Y} (H : EtaleRingedMapSource O g) :
    etaleModulePullback H ⊣ pushScheme H :=
  EtaleComplexesPullbackCoherence.etalePullPushAdjunction H

/- Through `changeIso`, the ring maps of the two charts agree with that of the square. -/
theorem ring_triangle (V : U.scheme.Etale) :
    letI := R.continuous
    letI := R'.continuous
    letI := L.continuous
    L.ringMap.hom.app (op V) ≫ R'.ringMap.hom.app (op ((etaleChange (U := U) f).obj V)) ≫
        (structurePresheaf (familySpace D T')).map (changeIso f R R' V).hom.op =
      R.ringMap.hom.app (op V) ≫ (square f (R.reindex.obj V)).ringMap := by
  rw [L.ringMap_eq, R.ringMap_eq, R'.ringMap_eq]
  let H := Scheme.Γ ⋙ forget₂ CommRingCat RingCat
  let W := (etaleChange (U := U) f).obj V
  change H.map (pullback.fst V.hom (projection f U)).op ≫ H.map (down R' W).op ≫
    H.map (changeIso f R R' V).hom.schemeMap.op =
    H.map (down R V).op ≫ H.map (projection f (R.reindex.obj V)).op
  erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, Category.assoc, change_fst]

/- Restriction of the direct image to a chart is the pushforward of the restriction. -/
def directCommutes :
    direct f C ⋙ chartModuleRestriction R ≅ chartModuleRestriction R' ⋙ pushScheme L := by
  letI := R.continuous
  letI := R'.continuous
  letI := L.continuous
  letI hL : (etaleBaseChange (projection f U)).IsContinuous U.scheme.smallEtaleTopology
      (chart f U).scheme.smallEtaleTopology := L.continuous
  letI hR : R'.reindex.IsContinuous (chartScheme f U).smallEtaleTopology
      (smallEtaleTopology (familySpace D T')) := R'.continuous
  letI := continuous f C
  letI := Functor.isContinuous_comp R.reindex (baseChange f) U.scheme.smallEtaleTopology
    (smallEtaleTopology (familySpace D T)) (smallEtaleTopology (familySpace D T'))
  letI := Functor.isContinuous_comp (etaleChange (U := U) f) R'.reindex U.scheme.smallEtaleTopology
    (chart f U).scheme.smallEtaleTopology (smallEtaleTopology (familySpace D T'))
  let φ := R.ringMap ≫ (R.reindex.sheafPushforwardContinuous RingCat.{u}
    U.scheme.smallEtaleTopology (smallEtaleTopology (familySpace D T))).map (ringMap f C)
  let ψ := L.ringMap ≫ ((etaleBaseChange (projection f U)).sheafPushforwardContinuous RingCat.{u}
    U.scheme.smallEtaleTopology (chart f U).scheme.smallEtaleTopology).map R'.ringMap
  refine (SheafOfModules.pushforwardComp R.ringMap (ringMap f C)) ≪≫ ?_ ≪≫
    (SheafOfModules.pushforwardComp L.ringMap R'.ringMap).symm
  refine (SheafOfModules.pushforwardCongr₂ (S := structureRing (familySpace D T'))
    (F := R.reindex ⋙ baseChange f) (G := etaleChange (U := U) f ⋙ R'.reindex)
    ψ (ψ := φ) (change f R R') ?_).symm
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  exact (Category.assoc _ _ _).trans (ring_triangle f R R' L V.unop)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## The comparison on the right adjoints of chart reindexing

The comparison is obtained by transposing the chart counit. It identifies the base change of
the fibre with the fibre of the base change, by pasting cartesian squares of represented sheaves.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies

universe u

variable {D : ProperSpaceSituation.{u}} {T' T : FamilyTest D} (f : T' ⟶ T)
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    {U : EtaleChart (familySpace D T)} (R : ChartRestrictionSource O U)
    (R' : ChartRestrictionSource O (chart f U)) (W : EtaleChart (familySpace D T))

private abbrev baseFiber := (fiber (U := U) W).choose
private abbrev newFiber := (fiber (U := chart f U) (chart f W)).choose

private abbrev changed := (etaleChange (U := U) f).obj (target (U := U) W)

private def exchange : changed (U := U) f W ⟶ target (U := chart f U) (chart f W) :=
  (siteAdj R').homEquiv _ _ ((changeIso f R R' (target (U := U) W)).inv ≫
    map f ((siteAdj R).counit.app W))

@[reassoc]
private theorem exchange_snd : (exchange f R R' W).left ≫ (newFiber (U := U) f W).snd =
    pullback.snd (baseFiber (U := U) W).snd (projection f U) :=
  MorphismProperty.Over.w (exchange f R R' W)

@[reassoc]
private theorem exchange_fst :
    (exchange f R R' W).left ≫ (newFiber (U := U) f W).fst ≫ projection f W =
    pullback.fst (baseFiber (U := U) W).snd (projection f U) ≫ (baseFiber (U := U) W).fst := by
  let V := target (U := U) W
  let a : R.reindex.obj V ⟶ W := (siteAdj R).counit.app W
  have ea : a.schemeMap = down R V ≫ (baseFiber (U := U) W).fst := by
    unfold a
    rw [siteAdj_counit]
    change down R V ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
  have e : (exchange f R R' W).left ≫ (newFiber (U := U) f W).fst =
      up R' (changed (U := U) f W) ≫ (changeIso f R R' V).inv.schemeMap ≫ (map f a).schemeMap := by
    rw [exchange, siteAdj_homEquiv]
    exact across_fst R' _ _ _
  rw [← Category.assoc, e, Category.assoc, Category.assoc, map_projection, ea]
  let i := changeIso f R R' V
  have h : i.inv.schemeMap ≫ projection f (R.reindex.obj V) ≫ down R V =
      down R' (changed (U := U) f W) ≫ pullback.fst V.hom (projection f U) := by
    rw [← change_fst f R R' V, ← Category.assoc]
    have hi : i.inv.schemeMap ≫ i.hom.schemeMap = 𝟙 _ := congrArg
      (fun a => a.schemeMap) i.inv_hom_id
    rw [hi, Category.id_comp]
  erw [← Category.assoc (projection f (R.reindex.obj V)), ← Category.assoc i.inv.schemeMap, h,
    Category.assoc, up_down_assoc]
  rfl

omit [SourceTheory] in
private theorem exchange_cartesian : IsPullback
    (represented.map (pullback.fst (baseFiber (U := U) W).snd (projection f U) ≫
      (baseFiber (U := U) W).fst))
    (represented.map (pullback.snd (baseFiber (U := U) W).snd (projection f U))) W.map
    ((chart f U).map ≫ sheafMap (familyMap f)) := by
  rw [chart_commutes, Functor.map_comp]
  exact (represented_cartesian (baseFiber (U := U) W).snd (projection f U)).paste_horiz
    (baseFiber (U := U) W).isPullback

private theorem exchange_pullback : IsPullback
    (represented.map ((exchange f R R' W).left ≫ (newFiber (U := U) f W).fst))
    (represented.map ((exchange f R R' W).left ≫ (newFiber (U := U) f W).snd))
    (chart f W).map (chart f U).map := by
  apply IsPullback.of_right _ _ (chart_cartesian f W)
  · erw [← Functor.map_comp, Category.assoc, exchange_fst, exchange_snd]
    exact exchange_cartesian f W
  · let P := newFiber (U := U) f W
    let b := (exchange f R R' W).left
    refine (congrArg (fun t => t ≫ (chart f W).map) (represented.map_comp b P.fst)).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => t ≫ (chart f U).map) (represented.map_comp b P.snd)).symm
    rw [Category.assoc, Category.assoc, P.commutes]

omit [SourceTheory] in
private theorem iso_from_pullbacks {C : Type*} [Category* C] {X Y A B S : C} {a : A ⟶ S}
    {b : B ⟶ S} {f : Y ⟶ A} {g : Y ⟶ B} (i : X ⟶ Y) (h : IsPullback f g a b)
    (h' : IsPullback (i ≫ f) (i ≫ g) a b) : IsIso i := by
  let r := h'.lift f g h.w
  refine ⟨r, h'.hom_ext ?_ ?_, h.hom_ext ?_ ?_⟩ <;>
    simp only [r, Category.assoc, IsPullback.lift_fst, IsPullback.lift_snd, Category.id_comp]

private theorem exchange_iso : IsIso (exchange f R R' W) := by
  have he := exchange_pullback f R R' W
  let P := newFiber (U := U) f W
  let g := (exchange f R R' W).left
  rw [represented.map_comp g P.fst, represented.map_comp g P.snd] at he
  have hm := iso_from_pullbacks (represented.map g) P.isPullback he
  have hg : IsIso g := isIso_of_reflects_iso g represented
  let F := Scheme.Etale.forget (chart f U).scheme ⋙ Over.forget _
  have : IsIso (F.map (exchange f R R' W)) := hg
  exact isIso_of_reflects_iso (exchange f R R' W) F

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## The direct image of a chart on modules

Restriction along the fibre functor, with scalars given by the counit of
the adjunction on sites, is right adjoint to chart restriction.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies

universe u

section Adjoint

variable {X : SourceSpace.{u}} {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    [SiteSource X] {U : EtaleChart X} (R : ChartRestrictionSource O U)

/- The functor `fiberFunctor R` is continuous for the small étale topologies. -/
theorem fiber_continuous : (fiberFunctor R).IsContinuous (smallEtaleTopology X)
    U.scheme.smallEtaleTopology := by
  have := reindex_cocontinuous R
  exact (siteAdj R).isContinuous_of_isCocontinuous _ _

/- The map from the structure ring of `X` to the pushforward of that of the chart `U`. -/
def fiberRing : letI := fiber_continuous R
    structureRing X ⟶ ((fiberFunctor R).sheafPushforwardContinuous RingCat.{u}
      (smallEtaleTopology X) U.scheme.smallEtaleTopology).obj (etaleStructureRing O U.scheme) := by
  letI := R.continuous
  letI := fiber_continuous R
  letI := ring_iso R
  let adj := (siteAdj R).sheafPushforwardContinuous (E := RingCat.{u})
    U.scheme.smallEtaleTopology (smallEtaleTopology X)
  exact adj.unit.app (structureRing X) ≫ ((fiberFunctor R).sheafPushforwardContinuous RingCat.{u}
    (smallEtaleTopology X) U.scheme.smallEtaleTopology).map (inv R.ringMap)

/- Pushforward of étale modules along `fiberFunctor R`. -/
def fiberModules : EtaleModules O U.scheme ⥤ Modules X :=
  letI := fiber_continuous R
  SheafOfModules.pushforward (F := fiberFunctor R) (fiberRing R)

/- Restriction to the chart is left adjoint to `fiberModules R`. -/
def moduleAdj : chartModuleRestriction R ⊣ fiberModules R := by
  letI := R.continuous
  letI := fiber_continuous R
  letI := ring_iso R
  refine SheafOfModules.pushforwardPushforwardAdj (siteAdj R) R.ringMap (fiberRing R) ?_ ?_
  · ext1
    refine NatTrans.ext (funext fun V => ?_)
    simp [fiberRing]
  · let H := (siteAdj R).sheafPushforwardContinuous (E := RingCat.{u})
      U.scheme.smallEtaleTopology (smallEtaleTopology X)
    let a := H.homEquiv (structureRing X) (etaleStructureRing O U.scheme) (inv R.ringMap)
    have ha : R.ringMap ≫ (H.homEquiv _ _).symm a = 𝟙 _ := by
      unfold a
      rw [Equiv.symm_apply_apply, IsIso.hom_inv_id]
    rw [Adjunction.homEquiv_symm_apply] at ha
    ext1
    refine NatTrans.ext (funext fun V => ?_)
    exact (Category.assoc _ _ _).trans (congrArg (fun g => g.hom.app V) ha)

end Adjoint

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Pullback of modules on an ordinary family chart

The square of direct images is transposed twice. The first transpose acts on sections by
the isomorphism exchanging the two fibre constructions. The second transpose therefore
identifies the restriction of the given module inverse image with the small-site pullback.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies

universe u

private theorem mate_app {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {F : A ⥤ B} {G : B ⥤ A} {F' : C ⥤ D} {G' : D ⥤ C} {L : A ⥤ C} {H : B ⥤ D}
    (a : F ⊣ G) (b : F' ⊣ G') (α : TwoSquare L F F' H) (N : B) :
    ((mateEquiv a b) α).app N = b.unit.app (L.obj (G.obj N)) ≫
      G'.map (α.app (G.obj N)) ≫ G'.map (H.map (a.counit.app N)) := by
  simp [mateEquiv]

variable {D : ProperSpaceSituation.{u}} {T' T : FamilyTest D} (f : T' ⟶ T)
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O) {U : EtaleChart (familySpace D T)}
    (R : ChartRestrictionSource O U) (R' : ChartRestrictionSource O (chart f U))
    (L : EtaleRingedMapSource O (projection f U))

/- The comparison of fibre modules obtained from `directCommutes` by taking mates. -/
private abbrev transposed : fiberModules R' ⋙ direct f C ⟶ pushScheme L ⋙ fiberModules R :=
  mateEquiv (G := direct f C) (H := pushScheme L) (moduleAdj R') (moduleAdj R)
    (directCommutes f C R R' L).hom

variable (N : EtaleModules O (chart f U).scheme) (W : EtaleChart (familySpace D T))

private theorem transposed_app :
    ((SheafOfModules.toSheaf _).map ((transposed f C R R' L).app N)).hom.app (op W) =
      N.val.presheaf.map (exchange f R R' W).op := by
  unfold transposed
  rw [mate_app, exchange, Adjunction.homEquiv_apply]
  let g := (changeIso f R R' (target (U := U) W)).inv
  let h := map f ((siteAdj R).counit.app W)
  let J := fiberFunctor R'
  let a := (siteAdj R').unit.app (changed (U := U) f W)
  change _ = N.val.presheaf.map (a ≫ J.map (g ≫ h)).op
  rw [J.map_comp, op_comp, op_comp, Category.assoc, N.val.presheaf.map_comp,
    N.val.presheaf.map_comp]
  rfl

private theorem transposed_isIso : IsIso (transposed f C R R' L) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun N => ?_)
  let G := SheafOfModules.toSheaf (structureRing (familySpace D T)) ⋙ sheafToPresheaf _ _
  have h : IsIso (G.map ((transposed f C R R' L).app N)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    rintro ⟨W⟩
    have := exchange_iso f R R' W
    change IsIso (((SheafOfModules.toSheaf _).map ((transposed f C R R' L).app N)).hom.app (op W))
    rw [transposed_app]
    infer_instance
  exact isIso_of_reflects_iso _ G

variable (P : ModulePullbackSource (familyMap f))

/- The comparison of pullback on the space with pullback on the chart. -/
def pullMate : chartModuleRestriction R ⋙ etaleModulePullback L ⟶
    P.functor ⋙ chartModuleRestriction R' :=
  (mateEquiv (G := chartModuleRestriction R) (H := chartModuleRestriction R')
    (adjunction f C P) (etaleAdj L)).symm (directCommutes f C R R' L).hom

/- The comparison map `pullMate f C R R' L P` is an isomorphism. -/
theorem pullMate_iso : IsIso (pullMate f C R R' L P) := by
  let a := adjunction f C P
  let b := etaleAdj L
  let c := moduleAdj R
  let d := moduleAdj R'
  let t := pullMate f C R R' L P
  have he : conjugateEquiv (a.comp d) (c.comp b) t = transposed f C R R' L := by
    rw [← iterated_mateEquiv_conjugateEquiv a b c d t]
    unfold t pullMate a b
    rw [Equiv.apply_symm_apply]
  have : IsIso (conjugateEquiv (a.comp d) (c.comp b) t) := by
    rw [he]
    exact transposed_isIso f C R R' L
  exact conjugateEquiv_of_iso (a.comp d) (c.comp b) t

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end
