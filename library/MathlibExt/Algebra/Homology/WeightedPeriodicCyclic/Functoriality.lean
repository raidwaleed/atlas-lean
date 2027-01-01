/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.SBI

/-!
# Actual coefficient maps of weighted periodic Laurent complexes

An actual mixed map acts on every Laurent coefficient by its original
weight-and-degree chain map. It preserves the genuine lower-support
condition, commutes with d+uε and retains the actual u-periodicity maps.
These are maps of the constructed cochain complexes, without a supplied
homology or periodic-outcome comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Functoriality

variable {R : Type u} [CommRing R] {G H : GradedMixed R}
    (f : MixedMap G H) (p n : ℤ)

/-- The original mixed coefficient maps commute with the actual Laurent incoming entry. -/
@[reassoc]
theorem mixedEntry_naturality (j : ℤ) :
    mixedEntry G p n j ≫ (f.map (p + j)).f (n + 1 - 2 * j) =
      (f.map (p + (j - 1))).f (n - 2 * (j - 1)) ≫ mixedEntry H p n j := by
  let v := p + (j - 1)
  let w := p + j
  let a := n - 2 * (j - 1)
  let b := n + 1 - 2 * j
  have hab : a + (-1 : ℤ) = b := by dsimp [a, b]; omega
  have hidx : (v + 1, b) = (w, b) :=
    Prod.ext (by dsimp [v, w]; omega) rfl
  let eG := (G.epsilon v).v a b hab
  let eH := (H.epsilon v).v a b hab
  let g : (G.weight (v + 1)).X b ⟶ (G.weight w).X b :=
    eqToHom (congrArg (fun t : ℤ × ℤ => (G.weight t.1).X t.2) hidx)
  let h : (H.weight (v + 1)).X b ⟶ (H.weight w).X b :=
    eqToHom (congrArg (fun t : ℤ × ℤ => (H.weight t.1).X t.2) hidx)
  let s := (f.map v).f a
  let m := (f.map (v + 1)).f b
  let t := (f.map w).f b
  have hNat : m ≫ h = g ≫ t :=
    eqToHom_naturality (fun z : ℤ × ℤ => (f.map z.1).f z.2) hidx
  have hEps : eG ≫ m = s ≫ eH := f.epsilon v a b hab
  change (eG ≫ g) ≫ t = s ≫ (eH ≫ h)
  calc
    (eG ≫ g) ≫ t = eG ≫ (g ≫ t) := Category.assoc eG g t
    _ = eG ≫ (m ≫ h) :=
      congrArg (fun z : (G.weight (v + 1)).X b ⟶ (H.weight w).X b => eG ≫ z) hNat.symm
    _ = (eG ≫ m) ≫ h := (Category.assoc eG m h).symm
    _ = (s ≫ eH) ≫ h :=
      congrArg (fun z : (G.weight v).X a ⟶ (H.weight (v + 1)).X b => z ≫ h) hEps
    _ = s ≫ (eH ≫ h) := Category.assoc s eH h

/-- The actual Laurent coefficient map retains each original mixed-map coordinate. -/
def termMap : LaurentProduct.laurent (factors G p n) ⟶ LaurentProduct.laurent (factors H p n) :=
  let a (j : ℤ) : factors G p n j ⟶ factors H p n j := (f.map (p + j)).f (n - 2 * j)
  ModuleCat.ofHom
    { toFun x := ⟨fun j => (a j).hom (x.val j), by
        obtain ⟨k, hk⟩ := x.property
        refine ⟨k, fun j hj => ?_⟩
        exact (congrArg (a j).hom (hk j hj)).trans (a j).hom.map_zero⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext j
        change (a j).hom (x.val j + y.val j) = (a j).hom (x.val j) + (a j).hom (y.val j)
        exact (a j).hom.map_add _ _
      map_smul' := by
        intro r x
        apply Subtype.ext
        funext j
        change (a j).hom (r • x.val j) = (RingHom.id R) r • (a j).hom (x.val j)
        exact (a j).hom.map_smul' r _ }

variable {p n} (M : ∀ q : ℤ, NegativeCyclicModel G q) (N : ∀ q : ℤ, NegativeCyclicModel H q)

/-- The original mixed coefficient maps act on bounded-Laurent periodic complexes. -/
def map (p : ℤ) : LaurentDifferential.complex M p ⟶ LaurentDifferential.complex N p :=
  CochainComplex.ofHom (fun n => termMap f p n) (fun n => by
    simp only [LaurentDifferential.complex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ fun x => ?_
    apply Subtype.ext
    funext j
    let a := (f.map (p + j)).f (n - 2 * j)
    let b := (f.map (p + j)).f (n + 1 - 2 * j)
    let c := (f.map (p + (j - 1))).f (n - 2 * (j - 1))
    let dG := (G.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j)
    let dH := (H.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j)
    let eG := mixedEntry G p n j
    let eH := mixedEntry H p n j
    have hd : dH.hom (a.hom (x.val j)) = b.hom (dG.hom (x.val j)) :=
      congrArg (fun q : factors G p n j ⟶ factors H p (n + 1) j => q.hom (x.val j))
        ((f.map (p + j)).comm (n - 2 * j) (n + 1 - 2 * j))
    have he : eH.hom (c.hom (x.val (j - 1))) = b.hom (eG.hom (x.val (j - 1))) :=
      (congrArg (fun q : factors G p n (j - 1) ⟶ factors H p (n + 1) j =>
        q.hom (x.val (j - 1))) (mixedEntry_naturality f p n j)).symm
    symm
    change dH.hom (a.hom (x.val j)) + eH.hom (c.hom (x.val (j - 1))) =
      b.hom (dG.hom (x.val j) + eG.hom (x.val (j - 1)))
    exact (congr($hd + $he)).trans (b.hom.map_add _ _).symm)

/-- The periodic cochain map has precisely the original Laurent coefficient maps. -/
@[simp]
theorem map_f (p n : ℤ) : (map f M N p).f n = termMap f p n := rfl

/-- The original coefficient maps commute with the actual finite-negative Laurent u shift. -/
@[reassoc]
theorem termMap_uCoeff (p n : ℤ) :
    termMap f p n ≫ Periodicity.uCoeff H p n =
      Periodicity.uCoeff G p n ≫ termMap f (p - 1) (n + 2) := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  apply Subtype.ext
  funext j
  have hidx : (p + (j - 1), n - 2 * (j - 1)) = (p - 1 + j, n + 2 - 2 * j) :=
    Prod.ext (by omega) (by omega)
  let eG : factors G p n (j - 1) ⟶ factors G (p - 1) (n + 2) j :=
    eqToHom (congrArg (fun t : ℤ × ℤ => (G.weight t.1).X t.2) hidx)
  let eH : factors H p n (j - 1) ⟶ factors H (p - 1) (n + 2) j :=
    eqToHom (congrArg (fun t : ℤ × ℤ => (H.weight t.1).X t.2) hidx)
  let a := (f.map (p + (j - 1))).f (n - 2 * (j - 1))
  let b := (f.map (p - 1 + j)).f (n + 2 - 2 * j)
  have h : a ≫ eH = eG ≫ b :=
    eqToHom_naturality (fun z : ℤ × ℤ => (f.map z.1).f z.2) hidx
  change eH.hom (a.hom (x.val (j - 1))) = b.hom (eG.hom (x.val (j - 1)))
  exact congrArg (fun q : factors G p n (j - 1) ⟶ factors H (p - 1) (n + 2) j =>
    q.hom (x.val (j - 1))) h

/-- Native u-periodicity is natural in the original mixed coefficient maps. -/
@[reassoc]
theorem periodicity_naturality (p : ℤ) :
    map f M N p ≫ (Periodicity.iso N p).hom =
      (Periodicity.iso M p).hom ≫
        (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map (map f M N (p - 1)) := by
  apply HomologicalComplex.hom_ext
  intro n
  let a := map f M N p
  let b := (Periodicity.iso N p).hom
  let c := (Periodicity.iso M p).hom
  let d := (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map (map f M N (p - 1))
  have h : a.f n ≫ b.f n = c.f n ≫ d.f n := by
    change termMap f p n ≫ Periodicity.uCoeff H p n =
      Periodicity.uCoeff G p n ≫ termMap f (p - 1) (n + 2)
    exact termMap_uCoeff f p n
  exact (HomologicalComplex.comp_f a b n).trans (h.trans (HomologicalComplex.comp_f c d n).symm)

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Functoriality
