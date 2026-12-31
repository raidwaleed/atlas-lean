/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasAlternating

/-!
# Ordered tuples over a change of base

A chart of tuples can be replaced by an isomorphic spectrum chart. After changing the base,
its inverse image still represents tuples of lifts. To verify this, pair arrows on the level
of schemes before lifting the result to the changed chart.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion (Tuples)
open scoped AlgebraicGeometry

universe u

variable {X : SourceSpace.{u}} {U V V' : EtaleChart X} {n : ℕ}

/- Transport of a representation of tuples along an isomorphism of charts. -/
def alongIso (t : Tuples U V n) (e : V' ≅ V) : Tuples U V' n where
  leg i := e.hom ≫ t.leg i
  assemble x := t.assemble x ≫ e.inv
  project x i := by rw [Category.assoc, Iso.inv_hom_id_assoc, t.project]
  unique a b h := (cancel_mono e.hom).mp (t.unique _ _ fun i => by
    rw [Category.assoc, Category.assoc, h])

/- The spectrum chart of an affine étale chart. -/
def affineChart (U : EtaleChart X) [IsAffine U.scheme] : AffineSourceChart X :=
  spectrum Γ(U.scheme, ⊤) (represented.map U.scheme.isoSpec.inv ≫ U.map)
    (EtaleChart.etale_precomp U U.scheme.isoSpec.inv)

/- An affine étale chart is isomorphic to its spectrum chart. -/
def affineIso (U : EtaleChart X) [IsAffine U.scheme] : (affineChart U).chart ≅ U where
  hom := ⟨U.scheme.isoSpec.inv, rfl⟩
  inv := ⟨U.scheme.isoSpec.hom, by
    change represented.map U.scheme.isoSpec.hom ≫ represented.map U.scheme.isoSpec.inv ≫ U.map =
      U.map
    rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]⟩
  hom_inv_id := ChartHom.ext U.scheme.isoSpec.inv_hom_id
  inv_hom_id := ChartHom.ext U.scheme.isoSpec.hom_inv_id

variable {D : ProperSpaceSituation.{u}} {T T' : FamilyTest D} (g : T' ⟶ T)
    {A B : EtaleChart (familySpace D T)} {W : EtaleChart (familySpace D T')}

/- A map to the chart `chart g A`, projected to `A`, commutes with the structure maps. -/
theorem map_point (x : W ⟶ chart g A) :
    represented.map (x.schemeMap ≫ projection g A) ≫ A.map = W.map ≫ sheafMap (familyMap g) := by
  rw [Functor.map_comp, Category.assoc, ← chart_commutes, ← Category.assoc, x.commutes]

/- The map to the base change of `pair A B` given by maps to those of `A` and `B`. -/
def combine (a : W ⟶ chart g A) (b : W ⟶ chart g B) : W ⟶ chart g (pair A B) := by
  let h := (map_point g a).trans (map_point g b).symm
  refine lift g (pairMap _ _ h) ?_
  rw [← (snd A B).commutes, ← Category.assoc, ← Functor.map_comp, pairMap_snd, map_point]

@[reassoc]
private theorem combine_fst (a : W ⟶ chart g A) (b : W ⟶ chart g B) :
    combine g a b ≫ map g (fst A B) = a := by
  apply lift_unique
  change ((combine g a b).schemeMap ≫ (map g (fst A B)).schemeMap) ≫ _ = _
  rw [Category.assoc, map_projection, ← Category.assoc, combine, lift_projection, pairMap_fst]

@[reassoc]
private theorem combine_snd (a : W ⟶ chart g A) (b : W ⟶ chart g B) :
    combine g a b ≫ map g (snd A B) = b := by
  apply lift_unique
  change ((combine g a b).schemeMap ≫ (map g (snd A B)).schemeMap) ≫ _ = _
  rw [Category.assoc, map_projection, ← Category.assoc, combine, lift_projection, pairMap_snd]

private theorem combine_ext (a b : W ⟶ chart g (pair A B))
    (ha : a ≫ map g (fst A B) = b ≫ map g (fst A B))
    (hb : a ≫ map g (snd A B) = b ≫ map g (snd A B)) : a = b := by
  have eq {Z : EtaleChart (familySpace D T)} (l : pair A B ⟶ Z) (h : a ≫ map g l = b ≫ map g l) :
      (a.schemeMap ≫ projection g (pair A B)) ≫ l.schemeMap =
        (b.schemeMap ≫ projection g (pair A B)) ≫ l.schemeMap := by
    rw [Category.assoc, Category.assoc, ← map_projection, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun i : W ⟶ chart g Z => i.schemeMap ≫ projection g Z) h
  exact lift_unique _ _ _ (pair_ext (eq _ ha) (eq _ hb))

/- The map to the base change of a tuple chart given by its components. -/
def assembleChange : ∀ {n : ℕ}, (Fin (n + 1) → (W ⟶ chart g A)) → (W ⟶ chart g (tuple A n))
  | 0, x => x 0
  | n + 1, x => combine g (x 0) (assembleChange (n := n) fun i => x i.succ)

/- The components of `assembleChange g x` are the maps `x i`. -/
theorem assembleChange_leg (x : Fin (n + 1) → (W ⟶ chart g A)) (i : Fin (n + 1)) :
    assembleChange g x ≫ (baseChange g).map (leg A n i) = x i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    change x 0 ≫ (baseChange g).map (𝟙 A) = x 0
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [assembleChange, leg_zero]; exact combine_fst _ _ _
    | succ i =>
      rw [assembleChange, leg_succ, Functor.map_comp, ← Category.assoc]
      rw [show combine g (x 0) (assembleChange g (n := n) (fun i => x i.succ)) ≫
        (baseChange g).map (snd A (tuple A n)) = _ from combine_snd _ _ _, ih]

/- Maps to the base change of a tuple chart are equal if their components are. -/
theorem change_ext (a b : W ⟶ chart g (tuple A n))
    (h : ∀ i, a ≫ (baseChange g).map (leg A n i) = b ≫ (baseChange g).map (leg A n i)) : a = b := by
  induction n with
  | zero =>
    have e : a ≫ (baseChange g).map (𝟙 A) = b ≫ (baseChange g).map (𝟙 A) := h 0
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at e
    exact e
  | succ n ih =>
    apply combine_ext g (A := A) (B := tuple A n) a b (h 0)
    apply ih
    intro i
    simpa only [leg_succ, Functor.map_comp, Category.assoc] using! h i.succ

/- The base change of a tuple chart represents tuples of maps. -/
def changedTuples (A : EtaleChart (familySpace D T)) (n : ℕ) :
    Tuples (chart g A) (chart g (tuple A n)) (n + 1) where
  leg i := (baseChange g).map (leg A n i)
  assemble := assembleChange g
  project := assembleChange_leg g
  unique := change_ext g

private theorem epi_base {P Q Y Z : FppfSheaf.{u}} {a : P ⟶ Q} {b : P ⟶ Y} {p : Q ⟶ Z} {q : Y ⟶ Z}
    (s : IsPullback a b p q) (h : Epi p) : Epi b := by
  let J := Scheme.fppfTopology.{u}
  have hl : Presheaf.IsLocallySurjective J p.hom := (Sheaf.isLocallySurjective_iff_epi p).2 h
  apply (Sheaf.isLocallySurjective_iff_epi b).mp
  constructor
  intro W y
  apply J.superset_covering _ (Presheaf.imageSieve_mem J p.hom (U := op W) (q.hom.app _ y))
  rintro V f ⟨x, hx⟩
  let u : represented.obj V ⟶ Q := J.uliftYonedaEquiv.{u + 1}.symm x
  let v : represented.obj V ⟶ Y := J.uliftYonedaEquiv.{u + 1}.symm (Y.obj.map f.op y)
  have e : u ≫ p = v ≫ q := by
    apply J.uliftYonedaEquiv.{u + 1}.injective
    rw [J.uliftYonedaEquiv_comp, J.uliftYonedaEquiv_comp, show J.uliftYonedaEquiv u = x from
      Equiv.apply_symm_apply _ _, show J.uliftYonedaEquiv v = _ from Equiv.apply_symm_apply _ _]
    exact hx.trans (NatTrans.naturality_apply q.hom f.op y).symm
  refine ⟨J.uliftYonedaEquiv.{u + 1} (s.lift u v e), ?_⟩
  rw [← J.uliftYonedaEquiv_comp, s.lift_snd]
  exact Equiv.apply_symm_apply _ _

/- If `A.map` is an epimorphism, so is the map of its base change. -/
theorem chart_epi (h : Epi A.map) : Epi (chart g A).map := epi_base (chart_cartesian g A) h

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
