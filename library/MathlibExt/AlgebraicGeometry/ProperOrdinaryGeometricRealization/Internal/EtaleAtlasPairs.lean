/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasBound
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryFamilyCharts
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Fibre products and a uniform bound for an affine chart

The separatedness hypothesis embeds the scheme representing an intersection into the relative
product over the base. Consequently affine charts over an affine base have affine intersection.
Apply the bound for an affine étale map to the self-intersection, using one field-valued point
as the reference point for a nonempty family of lifts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

universe u

variable {X : SourceSpace.{u}} (U V : EtaleChart X)

/- The fibre product chosen by the étale property of `U`. -/
def intersection := (U.etale V.scheme V.map).choose

/- The second projection of `intersection U V` is étale. -/
instance intersection_etale : Etale (intersection U V).snd := (U.etale V.scheme V.map).choose_spec

/- The fibre product of two charts, as a chart. -/
def pair : EtaleChart X where
  scheme := (intersection U V).scheme
  map := represented.map (intersection U V).snd ≫ V.map
  etale := EtaleChart.etale_precomp V _

/- The first projection of `pair U V`. -/
def fst : pair U V ⟶ U := ⟨(intersection U V).fst, (intersection U V).commutes⟩

/- The second projection of `pair U V`. -/
def snd : pair U V ⟶ V := ⟨(intersection U V).snd, rfl⟩

variable {U V} {S : Scheme.{u}} (a : S ⟶ U.scheme) (b : S ⟶ V.scheme)
    (e : represented.map a ≫ U.map = represented.map b ≫ V.map)

/- The map of schemes to `pair U V` given by a compatible pair. -/
def pairMap : S ⟶ (pair U V).scheme := (intersection U V).lift a b e

/- The map `pairMap a b e` followed by the first projection is `a`. -/
theorem pairMap_fst : pairMap a b e ≫ (fst U V).schemeMap = a := (intersection U V).lift_fst a b e

/- The map `pairMap a b e` followed by the second projection is `b`. -/
@[reassoc]
theorem pairMap_snd : pairMap a b e ≫ (snd U V).schemeMap = b := (intersection U V).lift_snd a b e

/- Maps to `pair U V` are equal if their projections are. -/
theorem pair_ext {a b : S ⟶ (pair U V).scheme}
    (h : a ≫ (fst U V).schemeMap = b ≫ (fst U V).schemeMap)
    (h' : a ≫ (snd U V).schemeMap = b ≫ (snd U V).schemeMap) : a = b :=
  (intersection U V).hom_ext h h'

/- The map of charts to `pair U V` given by its two components. -/
def pairing {W : EtaleChart X} (a : W ⟶ U) (b : W ⟶ V) : W ⟶ pair U V := by
  let e := a.commutes.trans b.commutes.symm
  refine ⟨pairMap a.schemeMap b.schemeMap e, ?_⟩
  rw [← (snd U V).commutes, ← Category.assoc, ← Functor.map_comp, pairMap_snd, b.commutes]

/- The map `pairing a b` followed by the first projection is `a`. -/
@[reassoc (attr := simp)]
theorem pairing_fst {W : EtaleChart X} (a : W ⟶ U) (b : W ⟶ V) : pairing a b ≫ fst U V = a :=
  ChartHom.ext (pairMap_fst a.schemeMap b.schemeMap (a.commutes.trans b.commutes.symm))

/- The map `pairing a b` followed by the second projection is `b`. -/
@[reassoc (attr := simp)]
theorem pairing_snd {W : EtaleChart X} (a : W ⟶ U) (b : W ⟶ V) : pairing a b ≫ snd U V = b :=
  ChartHom.ext (pairMap_snd a.schemeMap b.schemeMap (a.commutes.trans b.commutes.symm))

variable (U) in
/- At most `n` distinct field-valued points of `U` lie over a given point of `X`. -/
def Width (n : ℕ) : Prop := ∀ (K : Type u) [Field K] (x : represented.obj (Spec (.of K)) ⟶ X.sheaf)
    (m : ℕ) (f : Fin m → (Spec (.of K) ⟶ U.scheme)), (∀ i, represented.map (f i) ≫ U.map = x) →
      Function.Injective f → m ≤ n

private theorem width_of_pair {n : ℕ} (h : Bounded (snd U U).schemeMap n) : Width U n := by
  intro K _ x m f hx hf
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    let t (i : Fin (m + 1)) := pairMap (f i) (f 0) ((hx i).trans (hx 0).symm)
    refine h K (f 0) (m + 1) t (fun i => pairMap_snd _ _ _) ?_
    intro i j he
    apply hf
    have q := congrArg (fun a => a ≫ (fst U U).schemeMap) he
    simpa only [t, pairMap_fst] using q

variable {D : ProperSpaceSituation.{u}} {T T' : FamilyTest D}

/- Over an affine base, the fibre product of affine charts is affine. -/
theorem pair_affine [IsAffine T.scheme] (U V : EtaleChart (familySpace D T))
    [IsAffine U.scheme] [IsAffine V.scheme] : IsAffine (pair U V).scheme := by
  obtain ⟨P, hp⟩ := D.separated T.scheme T.map U V
  let q := relativeDiagonalMap (familyProjection D T) P
  have hq : IsClosedImmersion q := hp
  let i := represented.preimageIso
    ((intersection U V).isPullback.isoPullback ≪≫ P.isPullback.isoPullback.symm)
  have ha : IsAffine P.scheme := isAffine_of_isAffineHom q
  exact isAffine_of_isAffineHom i.hom

/- Over an affine base, an affine chart has bounded width. -/
theorem width [IsAffine T.scheme] (U : EtaleChart (familySpace D T)) [IsAffine U.scheme] :
    ∃ n, Width U n := by
  have ha := pair_affine U U
  have he := ChartHom.etale (snd U U)
  obtain ⟨n, h⟩ := bounded (snd U U).schemeMap
  exact ⟨n, width_of_pair h⟩

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
