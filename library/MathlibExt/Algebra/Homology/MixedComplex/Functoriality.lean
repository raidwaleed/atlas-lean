/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.MapFunctor

/-!
# Coefficient coherence for mixed complexes

The additive functor on mixed complexes retains its underlying chain maps. This file proves
fullness for fully faithful coefficient functors, compatibility with addition and whiskering
of natural transformations, and comparison isomorphisms for identity and composite functors.
It also lifts an additive equivalence of coefficient categories to mixed complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]

@[simp]
theorem Functor.mapMixedComplex_obj_underlying (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) :
    (F.mapMixedComplex.obj M).underlying =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.underlying :=
  F.mapMixedComplexObj_underlying M

@[simp]
theorem Functor.mapMixedComplex_obj_B (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) (n : ℕ) :
    (F.mapMixedComplex.obj M).B n = F.map (M.B n) :=
  F.mapMixedComplexObj_B M n

@[simp]
theorem Functor.mapMixedComplex_map_underlying (F : C ⥤ D) [F.Additive]
    {M N : MixedComplex C} (f : M ⟶ N) :
    (F.mapMixedComplex.map f).underlying =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying :=
  F.mapMixedComplexMap_underlying f

instance (F : C ⥤ D) [F.Additive] [F.Faithful] [F.Full] :
    F.mapMixedComplex.Full where
  map_surjective {M N} f := by
    obtain ⟨g, hg⟩ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map_surjective
      f.underlying
    have hcomponent (n : ℕ) : F.map (g.f n) = f.underlying.f n :=
      congrArg
        (fun a : (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.underlying ⟶
          (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj N.underlying => a.f n) hg
    refine ⟨{ underlying := g, comm_B' := ?_ }, ?_⟩
    · intro n
      apply F.map_injective
      rw [F.map_comp, F.map_comp, hcomponent n, hcomponent (n + 1)]
      exact f.comm_B n
    · apply MixedComplex.hom_ext
      exact hg

@[simp]
theorem NatTrans.mapMixedComplex_zero (F G : C ⥤ D) [F.Additive] [G.Additive] :
    (0 : F ⟶ G).mapMixedComplex = 0 := by
  apply NatTrans.ext
  funext M
  apply MixedComplex.hom_ext
  ext n
  rfl

@[simp]
theorem NatTrans.mapMixedComplex_add {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α β : F ⟶ G) :
    (α + β).mapMixedComplex = α.mapMixedComplex + β.mapMixedComplex := by
  apply NatTrans.ext
  funext M
  apply MixedComplex.hom_ext
  ext n
  rfl

/-- The identity coefficient isomorphism induces the identity mixed isomorphism. -/
@[simp]
theorem NatIso.mapMixedComplex_refl (F : C ⥤ D) [F.Additive] :
    NatIso.mapMixedComplex (Iso.refl F) = Iso.refl F.mapMixedComplex := by
  apply Iso.ext
  exact NatTrans.mapMixedComplex_id (F := F)

/-- Reversing coefficient isomorphisms reverses their mixed-complex comparisons. -/
@[simp]
theorem NatIso.mapMixedComplex_symm {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) :
    NatIso.mapMixedComplex e.symm = (NatIso.mapMixedComplex e).symm := by
  apply Iso.ext
  rfl

/-- Successive coefficient isomorphisms give the same mixed comparison as their composite. -/
theorem NatIso.mapMixedComplex_trans {F G H : C ⥤ D}
    [F.Additive] [G.Additive] [H.Additive] (e : F ≅ G) (e' : G ≅ H) :
    NatIso.mapMixedComplex (e ≪≫ e') = NatIso.mapMixedComplex e ≪≫ NatIso.mapMixedComplex e' := by
  apply Iso.ext
  exact NatTrans.mapMixedComplex_comp e.hom e'.hom

/-- Applying a first additive functor commutes with a later coefficient transformation. -/
theorem NatTrans.mapMixedComplex_whiskerLeft (F : C ⥤ D) [F.Additive]
    {G H : D ⥤ E} [G.Additive] [H.Additive] (α : G ⟶ H) :
    NatTrans.mapMixedComplex (Functor.whiskerLeft F α) =
      Functor.whiskerLeft F.mapMixedComplex (NatTrans.mapMixedComplex α) := by
  apply NatTrans.ext
  funext M
  apply MixedComplex.hom_ext
  ext n
  rfl

/-- Applying a later additive functor commutes with an earlier coefficient transformation. -/
theorem NatTrans.mapMixedComplex_whiskerRight {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) (H : D ⥤ E) [H.Additive] :
    NatTrans.mapMixedComplex (Functor.whiskerRight α H) =
      Functor.whiskerRight (NatTrans.mapMixedComplex α) H.mapMixedComplex := by
  apply NatTrans.ext
  funext M
  apply MixedComplex.hom_ext
  ext n
  rfl

/-- The identity additive functor induces the identity functor on mixed complexes. The
underlying comparison is the existing comparison for homological complexes. -/
@[implicit_reducible]
def Functor.mapMixedComplexIdIso (C : Type u₁) [Category.{v₁} C] [Preadditive C] :
    (𝟭 C).mapMixedComplex ≅ 𝟭 (MixedComplex C) :=
  NatIso.ofComponents (fun M =>
    let e := (Functor.mapHomologicalComplexIdIso C (ComplexShape.down ℕ)).app M.underlying
    { hom :=
        { underlying := e.hom
          comm_B' n := by
            change 𝟙 (M.underlying.X n) ≫ M.B n =
              M.B n ≫ 𝟙 (M.underlying.X (n + 1))
            simp }
      inv :=
        { underlying := e.inv
          comm_B' n := by
            change 𝟙 (M.underlying.X n) ≫ M.B n =
              M.B n ≫ 𝟙 (M.underlying.X (n + 1))
            simp }
      hom_inv_id := by
        apply MixedComplex.hom_ext
        exact e.hom_inv_id
      inv_hom_id := by
        apply MixedComplex.hom_ext
        exact e.inv_hom_id }) (by
    intro M N f
    apply MixedComplex.hom_ext
    exact (Functor.mapHomologicalComplexIdIso C (ComplexShape.down ℕ)).hom.naturality
      f.underlying)

/-- Comparison for a composite of additive functors. It is induced by the supplied
natural isomorphism, with no new chain or mixed-operator model. -/
@[implicit_reducible]
def Functor.mapMixedComplexCompIso {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    [F.Additive] [G.Additive] [H.Additive] (e : F ⋙ G ≅ H) :
    F.mapMixedComplex ⋙ G.mapMixedComplex ≅ H.mapMixedComplex :=
  NatIso.mapMixedComplex (F := F ⋙ G) (G := H) e

/-- An additive equivalence induces an equivalence of mixed-complex categories. -/
@[implicit_reducible]
def Equivalence.mapMixedComplex (e : C ≌ D) [e.functor.Additive] [e.inverse.Additive] :
    MixedComplex C ≌ MixedComplex D where
  functor := e.functor.mapMixedComplex
  inverse := e.inverse.mapMixedComplex
  unitIso := (Functor.mapMixedComplexIdIso C).symm ≪≫ NatIso.mapMixedComplex e.unitIso
  counitIso := NatIso.mapMixedComplex e.counitIso ≪≫ Functor.mapMixedComplexIdIso D
  functor_unitIso_comp M := by
    apply MixedComplex.hom_ext
    let E := e.mapHomologicalComplex (ComplexShape.down ℕ)
    change E.functor.map (E.unitIso.hom.app M.underlying) ≫
        E.counitIso.hom.app (E.functor.obj M.underlying) =
      𝟙 (E.functor.obj M.underlying)
    exact E.functor_unitIso_comp M.underlying

end CategoryTheory
