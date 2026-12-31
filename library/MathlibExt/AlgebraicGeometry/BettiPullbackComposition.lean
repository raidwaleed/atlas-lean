/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiFunctoriality
import MathlibExt.AlgebraicGeometry.BettiKunneth.Edge

/-!
# Composition of rational Betti pullbacks

The comparisons for the constant sheaf are fixed by adjunction. Transposing them verifies
compatibility with composition before passing to `Ext` and then to shifted morphisms.
-/

public section

namespace MathlibExt.AlgebraicGeometry.BettiFunctoriality

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat CategoryTheory.Abelian
open PerverseSheaves BettiRealization BettiKunneth

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] CategoryTheory.Abelian.toPreadditive
variable {X Y Z : TopCat.{0}}

private theorem adjCompare {C D : Type*} [Category* C] [Category* D] {F F' : C ⥤ D}
    {G : D ⥤ C} (a : F ⊣ G) (b : F' ⊣ G) {x : C} {y : D} (u : F'.obj x ⟶ y) :
    a.homEquiv x y ((a.leftAdjointUniq b).hom.app x ≫ u) = b.homEquiv x y u := by
  rw [a.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    b.homEquiv_unit]

private noncomputable abbrev gl (X : TopCat.{0}) : constantFunctor X ⊣ globalSections X :=
  constantSheafAdj _ _ (isTerminalTop (α := Opens X))

private theorem transposeUnit (f : X ⟶ Y) {A : RationalSheaf X} (u : rationalConstantSheaf X ⟶ A) :
    (gl Y).homEquiv (ModuleCat.of ℚ ℚ) ((pf f).obj A)
      ((pbAdj f).homEquiv _ _ ((unitPb f).hom ≫ u)) = (gl X).homEquiv _ _ u := by
  have h := adjCompare ((gl Y).comp (pbAdj f)) (gl X) (x := ModuleCat.of ℚ ℚ) u
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply] at h
  exact h

private theorem compUnit (f : X ⟶ Y) (g : Y ⟶ Z) : ∃ e : pb g ⋙ pb f ≅ pb (f ≫ g),
    e.hom.app (rationalConstantSheaf Z) ≫ (unitPb (f ≫ g)).hom =
      (pb f).map (unitPb g).hom ≫ (unitPb f).hom := by
  let c : pb (f ≫ g) ⊣ pf f ⋙ pf g := pbAdj (f ≫ g)
  let a := (pbAdj g).comp (pbAdj f)
  refine ⟨a.leftAdjointUniq c, ?_⟩
  apply (a.homEquiv _ _).injective
  refine (adjCompare a c (unitPb (f ≫ g)).hom).trans ?_
  dsimp only [a]
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left]
  apply ((gl Z).homEquiv (ModuleCat.of ℚ ℚ) _).injective
  refine Eq.trans ?_ (transposeUnit g ((pbAdj f).homEquiv _ _ (unitPb f).hom)).symm
  simpa only [Category.comp_id] using! (transposeUnit (f ≫ g) (𝟙 _)).trans
    (transposeUnit f (𝟙 _)).symm

private theorem pbExt_comp (f : X ⟶ Y) (g : Y ⟶ Z) {k : ℕ}
    (a : Ext (rationalConstantSheaf Z) (rationalConstantSheaf Z) k) :
    pbExt f (pbExt g a) = pbExt (f ≫ g) a := by
  obtain ⟨e, he⟩ := compUnit f g
  have hi : (unitPb f).inv ≫ (pb f).map (unitPb g).inv ≫ e.hom.app (rationalConstantSheaf Z) =
      (unitPb (f ≫ g)).inv := by
    rw [← cancel_mono (unitPb (f ≫ g)).hom, Category.assoc, Category.assoc, he,
      ← Category.assoc ((pb f).map _), ← Functor.map_comp, Iso.inv_hom_id, (pb f).map_id,
      Category.id_comp, Iso.inv_hom_id, Iso.inv_hom_id]
  unfold pbExt
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_mapExactFunctor, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← he, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero (a.mapExactFunctor (pb g ⋙ pb f)),
    Ext.mapExactFunctor_comp_mk₀_natTransApp a e.hom, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc ((pb f).map _), Ext.mk₀_comp_mk₀_assoc, hi]

universe u v w w'

private theorem conjugate_hom {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{u} C] [HasExt.{v} D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A : C} {B : D} (e : F.obj A ≅ B) {k : ℕ} (a : Ext A A k) :
    let j := (F.mapDerivedCategorySingleFunctor 0).app A ≪≫
      (DerivedCategory.singleFunctor D 0).mapIso e
    ((Ext.mk₀ e.inv).comp ((a.mapExactFunctor F).comp (Ext.mk₀ e.hom) (add_zero k))
      (zero_add k)).hom = j.inv ≫ ShiftedHom.map a.hom F.mapDerivedCategory ≫ j.hom⟦(k : ℤ)⟧' := by
  dsimp only
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Ext.comp_hom, Ext.mk₀_hom,
    ShiftedHom.comp_mk₀, Ext.mapExactFunctor_hom]
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rfl

private theorem pbExt_hom (f : X ⟶ Y) {k : ℕ}
    (a : Ext (rationalConstantSheaf Y) (rationalConstantSheaf Y) k) :
    (pbExt f a).hom = cohomologyPullback f k a.hom := by
  rw [cohomologyPullback_apply]
  exact conjugate_hom (pb f) (unitPb f) a

/-- For composable continuous maps the rational Betti pullback of the composite equals the
successive pullbacks in reverse order, in every integer degree. -/
theorem cohomologyPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) (a : Cohomology Z n) :
    cohomologyPullback f n (cohomologyPullback g n a) = cohomologyPullback (f ≫ g) n a := by
  by_cases hn : n < 0
  · have ha : a = 0 := by
      have : DerivedCategory.TStructure.t.IsGE ((rationalUnit Z)⟦n⟧) (-n) :=
        DerivedCategory.TStructure.t.isGE_shift _ 0 n (-n) (by omega)
      exact DerivedCategory.TStructure.t.zero a 0 (-n) (by omega)
    rw [ha, map_zero, map_zero, map_zero]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = n := ⟨n.toNat, by omega⟩
  obtain ⟨b, hb⟩ := Ext.homEquiv.surjective a
  change b.hom = a at hb
  rw [← hb, ← pbExt_hom, ← pbExt_hom, pbExt_comp, pbExt_hom]

private theorem conjugate_comp {C : Type*} [Category* C] [HasShift C ℤ] {A B : C}
    (e : A ≅ B) {i j n : ℤ} (a : ShiftedHom A A i) (b : ShiftedHom A A j) (h : j + i = n) :
    e.inv ≫ ShiftedHom.comp a b h ≫ e.hom⟦n⟧' =
      ShiftedHom.comp (e.inv ≫ a ≫ e.hom⟦i⟧') (e.inv ≫ b ≫ e.hom⟦j⟧') h := by
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (shiftFunctor C i) e.hom, e.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← (shiftFunctorAdd' C j i n h).inv.naturality]
  rfl

/-- Rational Betti pullback along a continuous map preserves the Yoneda product, written in
any integer degree equal to the sum of the two degrees. -/
theorem cohomologyPullback_shiftedComp (f : X ⟶ Y) {i j n : ℤ}
    (a : Cohomology Y i) (b : Cohomology Y j) (h : j + i = n) :
    cohomologyPullback f n (ShiftedHom.comp a b h) =
      ShiftedHom.comp (cohomologyPullback f i a) (cohomologyPullback f j b) h := by
  rw [cohomologyPullback_apply, ShiftedHom.map_comp, cohomologyPullback_apply,
    cohomologyPullback_apply]
  exact conjugate_comp _ _ _ _

end MathlibExt.AlgebraicGeometry.BettiFunctoriality
