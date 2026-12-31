/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasImages

/-!
# Fibres of the filtration by distinct lifts

A field-valued point of a test belongs to the image of the ordered chart if it admits the
required distinct lifts over that field. At a point outside the next open any further lift
must therefore occur among the entries already given. Two enumerations then differ by a
unique permutation of the labels.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open scoped AlgebraicGeometry

universe u

variable {X : SourceSpace.{u}} {U W : EtaleChart X} {n : ℕ} {Y : Scheme.{u}}
    {z : represented.obj Y ⟶ X.sheaf}

private theorem tuple_scheme (a : Fin (n + 1) → (Y ⟶ U.scheme))
    (ha : ∀ i, represented.map (a i) ≫ U.map = z) :
    ∃ q : Y ⟶ (tuple U n).scheme, represented.map q ≫ (tuple U n).map = z ∧
      ∀ i, q ≫ (leg U n i).schemeMap = a i := by
  induction n with
  | zero =>
    refine ⟨a 0, ha 0, fun i => ?_⟩
    obtain rfl : i = 0 := by omega
    exact Category.comp_id _
  | succ n ih =>
    obtain ⟨b, hb, h⟩ := ih (fun i => a i.succ) (fun i => ha i.succ)
    let e := (ha 0).trans hb.symm
    refine ⟨pairMap _ _ e, ?_, ?_⟩
    · change represented.map (pairMap _ _ e) ≫ (pair U (tuple U n)).map = _
      rw [← (snd U (tuple U n)).commutes, ← Category.assoc, ← Functor.map_comp, pairMap_snd, hb]
    · intro i
      cases i using Fin.cases with
      | zero => exact pairMap_fst _ _ _
      | succ j =>
        change pairMap _ _ e ≫ (snd U (tuple U n)).schemeMap ≫ (leg U n j).schemeMap = _
        rw [pairMap_snd_assoc, h]

variable [IsAffine U.scheme] [IsAffine (pair U U).scheme] {K : Type u} [Field K]

private theorem ordered_point (a : Fin (n + 1) → (Spec (.of K) ⟶ U.scheme))
    (hi : Function.Injective a)
    {y : represented.obj (Spec (.of K)) ⟶ X.sheaf} (ha : ∀ i, represented.map (a i) ≫ U.map = y) :
    ∃ q : Spec (.of K) ⟶ (orderedChart U n).scheme, represented.map q ≫ (orderedChart U n).map = y ∧
      ∀ i, q ≫ (entry U n i).schemeMap = a i := by
  obtain ⟨f, hf, he⟩ := tuple_scheme a ha
  have hd : f.appTop.hom (distinct U n) = 1 := by
    apply (distinct_at U n _).mpr
    rw [show (fun i => f ≫ (leg U n i).schemeMap) = a from funext he]
    exact hi
  have hs : Set.range f ⊆ Set.range (locus U n).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change f x ∈ locus U n
    rw [← Scheme.Hom.mem_preimage, locus, Scheme.preimage_basicOpen_top, hd, Scheme.basicOpen_one]
    trivial
  let q := IsOpenImmersion.lift (locus U n).ι f hs
  have hq : q ≫ (locus U n).ι = f := IsOpenImmersion.lift_fac _ _ _
  refine ⟨q, ?_, fun i => ?_⟩
  · change represented.map q ≫ represented.map (locus U n).ι ≫ (tuple U n).map = _
    rw [← Category.assoc, ← Functor.map_comp, hq, hf]
  · change q ≫ (locus U n).ι ≫ (leg U n i).schemeMap = _
    rw [← Category.assoc, hq, he]

private theorem mem_of_lifts (p : Spec (.of K) ⟶ W.scheme)
    (a : Fin (n + 1) → (Spec (.of K) ⟶ U.scheme))
    (hi : Function.Injective a) (ha : ∀ i, represented.map (a i) ≫ U.map = represented.map p ≫
      W.map) :
    p default ∈ level U n W := by
  obtain ⟨q, hq, -⟩ := ordered_point a hi ha
  refine ⟨pairMap q p hq default, ?_⟩
  rw [← Scheme.Hom.comp_apply, pairMap_snd]

variable (p : Spec (.of K) ⟶ W.scheme) (a : Fin (n + 1) → (Spec (.of K) ⟶ U.scheme))
    (hi : Function.Injective a) (ha : ∀ i, represented.map (a i) ≫ U.map = represented.map p ≫
      W.map)
    (hp : p default ∉ level U (n + 1) W)

include hi ha hp in
private theorem exhausted (b : Spec (.of K) ⟶ U.scheme)
    (hb : represented.map b ≫ U.map = represented.map p ≫ W.map) : b ∈ Set.range a := by
  by_contra h
  apply hp
  apply mem_of_lifts p (Fin.cons b a) (Fin.cons_injective_of_injective h hi)
  intro i
  cases i using Fin.cases with
  | zero => exact hb
  | succ j => exact ha j

include hi ha hp in
/- Off the next level, two enumerations of the lifts of a point differ by a unique permutation. -/
theorem enumerate (b : Fin (n + 1) → (Spec (.of K) ⟶ U.scheme)) (hj : Function.Injective b)
    (hb : ∀ i, represented.map (b i) ≫ U.map = represented.map p ≫ W.map) :
    ∃! σ : Equiv.Perm (Fin (n + 1)), ∀ i, a (σ i) = b i := by
  choose f hf using fun i => exhausted p a hi ha hp (b i) (hb i)
  have h : Function.Injective f := fun i j e => hj ((hf i).symm.trans ((congrArg a e).trans (hf j)))
  refine ⟨Equiv.ofBijective f ⟨h, Finite.surjective_of_injective h⟩, hf, ?_⟩
  intro τ hτ
  exact Equiv.ext fun i => hi ((hτ i).trans (hf i).symm)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
