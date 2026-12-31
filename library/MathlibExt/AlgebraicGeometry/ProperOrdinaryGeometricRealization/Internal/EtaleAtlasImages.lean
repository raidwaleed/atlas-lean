/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasOrdered
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Images of charts and the filtration by numbers of lifts

The image of a chart is specified on every test scheme by an open subset. Membership at a
geometric point is equivalent to existence of a lift, hence is compatible both with changing
tests and with changing the base family. For an affine atlas the charts of ordered distinct
lifts give a decreasing sequence of such opens, with quasi-compact values on affine tests.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open scoped AlgebraicGeometry

universe u

variable {X : SourceSpace.{u}} (U W : EtaleChart X)

/- The image of `U` in `W`, as an open. -/
def imageOn : W.scheme.Opens :=
  ⟨Set.range (snd U W).schemeMap, by
    have := ChartHom.etale (snd U W)
    exact (snd U W).schemeMap.isOpenMap.isOpen_range⟩

/- Every point of a scheme is the image of a point over a separably closed field. -/
theorem geometric_point {Y : Scheme.{u}} (y : Y) :
    ∃ (K : Type u) (_ : Field K) (_ : IsSepClosed K) (p : Spec (.of K) ⟶ Y), p default = y := by
  let K := SeparableClosure (Y.residueField y)
  refine ⟨K, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) K)) ≫ Y.fromSpecResidueField y, ?_⟩
  exact Y.fromSpecResidueField_apply y _

private theorem image_iff {K : Type u} [Field K] [IsSepClosed K] (p : Spec (.of K) ⟶ W.scheme) :
    p default ∈ imageOn U W ↔ ∃ q : Spec (.of K) ⟶ U.scheme,
      represented.map q ≫ U.map = represented.map p ≫ W.map := by
  constructor
  · rintro ⟨z, hz⟩
    have := ChartHom.etale (snd U W)
    obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (snd U W).schemeMap p z hz
    refine ⟨l ≫ (fst U W).schemeMap, ?_⟩
    rw [← hl, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      (fst U W).commutes, (snd U W).commutes]
  · rintro ⟨q, hq⟩
    refine ⟨pairMap q p hq default, ?_⟩
    rw [← Scheme.Hom.comp_apply, pairMap_snd]

variable {W} {V : EtaleChart X}

/- The preimage of `imageOn U V` along a map of charts `f` is `imageOn U W`. -/
theorem preimage_imageOn (f : W ⟶ V) : f.schemeMap ⁻¹ᵁ imageOn U V = imageOn U W := by
  ext x
  obtain ⟨K, hK, hs, p, rfl⟩ := geometric_point x
  change (p ≫ f.schemeMap) default ∈ imageOn U V ↔ p default ∈ imageOn U W
  rw [image_iff, image_iff, Functor.map_comp, Category.assoc, f.commutes]

private theorem image_mono (f : U ⟶ V) : imageOn U W ≤ imageOn V W := by
  intro x hx
  obtain ⟨K, hK, hs, p, rfl⟩ := geometric_point x
  obtain ⟨q, hq⟩ := (image_iff U W p).mp hx
  refine (image_iff V W p).mpr ⟨q ≫ f.schemeMap, ?_⟩
  rw [Functor.map_comp, Category.assoc, f.commutes, hq]

/- The image of `U` in itself is everything. -/
theorem image_self : imageOn U U = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨K, hK, hs, p, rfl⟩ := geometric_point x
  exact (image_iff U U p).mpr ⟨p, rfl⟩

private theorem image_top (h : Epi U.map) (W : EtaleChart X) : imageOn U W = ⊤ := by
  have he := atlas_surjective h W (intersection W U)
  apply top_unique
  intro x _
  obtain ⟨z, hz⟩ := he.surj x
  let a := pairing (snd W U) (fst W U)
  refine ⟨a.schemeMap z, ?_⟩
  have e : a.schemeMap ≫ (snd U W).schemeMap = (fst W U).schemeMap :=
    congrArg ChartHom.schemeMap (pairing_snd _ _)
  rw [← Scheme.Hom.comp_apply, e]
  exact hz

variable {D : ProperSpaceSituation.{u}} {T T' : FamilyTest D} (g : T' ⟶ T)
    (A : EtaleChart (familySpace D T))

/- The image of an affine chart in an affine chart is quasi-compact. -/
theorem image_compact [IsAffine T.scheme] [IsAffine A.scheme] (Z : EtaleChart (familySpace D T))
    [IsAffine Z.scheme] : IsCompact (imageOn A Z : Set Z.scheme) := by
  have := pair_affine A Z
  exact isCompact_range (snd A Z).schemeMap.continuous

/- The preimage of `imageOn A Y` under base change is the image of `chart g A`. -/
theorem image_change (Z : EtaleChart (familySpace D T')) (Y : EtaleChart (familySpace D T))
    (f : Z.scheme ⟶ Y.scheme) (h : Z.map ≫ sheafMap (familyMap g) = represented.map f ≫ Y.map) :
    f ⁻¹ᵁ imageOn A Y = imageOn (chart g A) Z := by
  ext z
  obtain ⟨K, hK, hs, p, rfl⟩ := geometric_point z
  change (p ≫ f) default ∈ imageOn A Y ↔ p default ∈ imageOn (chart g A) Z
  have e : represented.map (p ≫ f) ≫ Y.map = (represented.map p ≫ Z.map) ≫ sheafMap
    (familyMap g) := by
    rw [Functor.map_comp, Category.assoc, ← h, Category.assoc]
  simp only [image_iff, e]
  constructor
  · rintro ⟨q, hq⟩
    let i := (chart_cartesian g A).lift _ _ hq
    refine ⟨represented.preimage i, ?_⟩
    rw [Functor.map_preimage]
    exact (chart_cartesian g A).lift_snd _ _ _
  · rintro ⟨q, hq⟩
    refine ⟨q ≫ projection g A, ?_⟩
    rw [Functor.map_comp, Category.assoc, ← chart_commutes, ← Category.assoc, hq]

section Filtration

variable [IsAffine U.scheme] [IsAffine (pair U U).scheme]

/- The image in `W` of the chart of `n + 1` distinct lifts. -/
def level (n : ℕ) (W : EtaleChart X) := imageOn (orderedChart U n) W

/- If `U.map` is an epimorphism, the level `0` is everything. -/
theorem level_zero (h : Epi U.map) (W : EtaleChart X) : level U 0 W = ⊤ := by
  apply top_unique
  rw [← image_top U h W]
  exact image_mono U (singleton U)

end Filtration

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
