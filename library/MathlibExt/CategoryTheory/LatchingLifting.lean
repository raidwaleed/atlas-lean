/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.CosimplicialDGMappingModels
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Lifting morphisms out of latching objects

Let `D` be a cosimplicial object with chosen latching objects. A morphism out of the `n`-th
latching object lifts along `p : E ⟶ B` as soon as the lifting problems for the latching maps in
degrees `m < n` can be solved. The lift is constructed by induction on the dimension of the faces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExt.CategoryTheory.CosimplicialDGMappingModels

universe w v

variable {C : Type v} [Category.{w} C] (D : SimplexCategory ⥤ C)

/-- The composite of a proper face of a proper face. -/
def LatchingIndex.comp {n : SimplexCategory} (a : LatchingIndex n)
    (b : LatchingIndex a.obj.left) : LatchingIndex n :=
  ⟨Over.mk (b.obj.hom ≫ a.obj.hom), b.property.1.trans a.property.1, by
    have := a.property.2.comp b.property.2
    exact this⟩

/-- The inclusion of a composite face in the second face. -/
def LatchingIndex.compHom {n : SimplexCategory} (a : LatchingIndex n)
    (b : LatchingIndex a.obj.left) : a.comp b ⟶ a :=
  ObjectProperty.homMk (Over.homMk b.obj.hom rfl)

/-- The functoriality of the composite of proper faces. -/
def LatchingIndex.compMap {n : SimplexCategory} (a : LatchingIndex n)
    {b b' : LatchingIndex a.obj.left} (f : b ⟶ b') : a.comp b ⟶ a.comp b' :=
  ObjectProperty.homMk (Over.homMk f.hom.left (by
    change f.hom.left ≫ b'.obj.hom ≫ a.obj.hom = b.obj.hom ≫ a.obj.hom
    rw [← Category.assoc, Over.w]))

/-- A morphism between proper faces is injective. -/
theorem LatchingIndex.mono_left {n : SimplexCategory} {a a' : LatchingIndex n} (f : a ⟶ a') :
    Mono f.hom.left := by
  have h : Mono a.obj.hom := SimplexCategory.mono_iff_injective.2 a.property.2
  rw [← Over.w f.hom] at h
  exact mono_of_mono f.hom.left a'.obj.hom

private theorem eq_of_len_eq_aux {n l l' : SimplexCategory} (x : l ⟶ n) (x' : l' ⟶ n)
    (hx : latchingProperty n (Over.mk x)) (hx' : latchingProperty n (Over.mk x'))
    (f : (⟨Over.mk x, hx⟩ : LatchingIndex n) ⟶ ⟨Over.mk x', hx'⟩) (h : l.len = l'.len) :
    ∃ e : (⟨Over.mk x, hx⟩ : LatchingIndex n) = ⟨Over.mk x', hx'⟩, f = eqToHom e := by
  obtain rfl : l = l' := SimplexCategory.ext h
  have : Mono (f.hom.left : l ⟶ l) := LatchingIndex.mono_left f
  have hf : (f.hom.left : l ⟶ l) = 𝟙 l := SimplexCategory.eq_id_of_mono (f.hom.left : l ⟶ l)
  have hw : (f.hom.left : l ⟶ l) ≫ x' = x := Over.w f.hom
  obtain rfl : x' = x := (Category.id_comp x').symm.trans ((congrArg (· ≫ x') hf).symm.trans hw)
  exact ⟨rfl, ObjectProperty.hom_ext _ (Over.OverMorphism.ext hf)⟩

/-- A morphism between proper faces of the same dimension is an identity. -/
theorem LatchingIndex.eq_of_len_eq {n : SimplexCategory} {a a' : LatchingIndex n} (f : a ⟶ a')
    (h : a.obj.left.len = a'.obj.left.len) : ∃ e : a = a', f = eqToHom e :=
  eq_of_len_eq_aux a.obj.hom a'.obj.hom a.property a'.property f h

variable (L : ∀ m : SimplexCategory, ColimitCocone (latchingDiagram D m))

/-- The latching map of a cosimplicial object with chosen latching objects. -/
abbrev latchingMap (m : SimplexCategory) : (L m).cocone.pt ⟶ D.obj m :=
  (L m).isColimit.desc (latchingCocone D m)

/-- The latching map restricts along each coprojection to the corresponding diagram map. -/
@[reassoc]
theorem ι_latchingMap (m : SimplexCategory) (b : LatchingIndex m) :
    (L m).cocone.ι.app b ≫ latchingMap D L m = D.map b.obj.hom :=
  (L m).isColimit.fac _ _

@[reassoc]
private theorem map_comp_ι {n : SimplexCategory} (a : LatchingIndex n)
    (b : LatchingIndex a.obj.left) :
    D.map b.obj.hom ≫ (L n).cocone.ι.app a = (L n).cocone.ι.app (a.comp b) :=
  (L n).cocone.w (a.compHom b)

/-- **Lifting out of a latching object.** If the lifting problems of `p` against the latching maps
of the proper faces can be solved, then morphisms out of the latching object lift along `p`. -/
theorem exists_lift_of_latching {n : SimplexCategory} {E B : C} (p : E ⟶ B)
    (g : (L n).cocone.pt ⟶ B)
    (H : ∀ (a : LatchingIndex n) (u : (L a.obj.left).cocone.pt ⟶ E),
      u ≫ p = latchingMap D L a.obj.left ≫ (L n).cocone.ι.app a ≫ g →
      ∃ t : D.obj a.obj.left ⟶ E, latchingMap D L a.obj.left ≫ t = u ∧
        t ≫ p = (L n).cocone.ι.app a ≫ g) :
    ∃ g' : (L n).cocone.pt ⟶ E, g' ≫ p = g := by
  have key (N : ℕ) : ∃ t : ∀ a : LatchingIndex n, a.obj.left.len < N → (D.obj a.obj.left ⟶ E),
      (∀ a h, t a h ≫ p = (L n).cocone.ι.app a ≫ g) ∧
      ∀ (a a' : LatchingIndex n) (f : a ⟶ a') (h h'), D.map f.hom.left ≫ t a' h' = t a h := by
    induction N with
    | zero => exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨t, ht₁, ht₂⟩ := ih
      -- the boundary of a face of dimension `N`
      have hlt (a : LatchingIndex n) (ha : a.obj.left.len = N) (b : LatchingIndex a.obj.left) :
          (a.comp b).obj.left.len < N := ha ▸ b.property.1
      have hu (a : LatchingIndex n) (ha : a.obj.left.len = N) :
          ∃ u : (L a.obj.left).cocone.pt ⟶ E, ∀ b, (L a.obj.left).cocone.ι.app b ≫ u =
            t (a.comp b) (hlt a ha b) := by
        let c : Cocone (latchingDiagram D a.obj.left) :=
          { pt := E
            ι :=
              { app b := t (a.comp b) (hlt a ha b)
                naturality b b' f :=
                  (ht₂ _ _ (a.compMap f) _ _).trans (Category.comp_id _).symm } }
        exact ⟨(L a.obj.left).isColimit.desc c, fun b ↦ (L a.obj.left).isColimit.fac c b⟩
      have hs (a : LatchingIndex n) (ha : a.obj.left.len = N) :
          ∃ s : D.obj a.obj.left ⟶ E, s ≫ p = (L n).cocone.ι.app a ≫ g ∧
            ∀ b, D.map b.obj.hom ≫ s = t (a.comp b) (hlt a ha b) := by
        obtain ⟨u, hu⟩ := hu a ha
        obtain ⟨s, hs₁, hs₂⟩ := H a u ((L a.obj.left).isColimit.hom_ext fun b ↦ by
          rw [← Category.assoc, hu]
          refine (ht₁ _ _).trans ?_
          rw [ι_latchingMap_assoc]
          exact (congrArg (· ≫ g) (map_comp_ι D L a b)).symm.trans (Category.assoc _ _ _))
        refine ⟨s, hs₂, fun b ↦ Eq.trans ?_ (hu b)⟩
        rw [← hs₁, ι_latchingMap_assoc]
        rfl
      choose s hs₁ hs₂ using hs
      refine ⟨fun a h ↦ if h' : a.obj.left.len < N then t a h' else
        s a (le_antisymm (Nat.lt_succ_iff.1 h) (not_lt.1 h')), fun a h ↦ ?_, fun a a' f h h' ↦ ?_⟩
      · dsimp only
        by_cases h' : a.obj.left.len < N
        · rw [dite_eq_left h', ht₁]
        · rw [dite_eq_right h', hs₁]
      · dsimp only
        have := LatchingIndex.mono_left f
        have hle : a.obj.left.len ≤ a'.obj.left.len := SimplexCategory.len_le_of_mono f.hom.left
        by_cases h₁ : a'.obj.left.len < N
        · rw [dite_eq_left h₁, dite_eq_left (hle.trans_lt h₁)]
          exact ht₂ _ _ f _ _
        · have ha' : a'.obj.left.len = N := le_antisymm (Nat.lt_succ_iff.1 h') (not_lt.1 h₁)
          by_cases h₂ : a.obj.left.len < N
          · rw [dite_eq_right h₁, dite_eq_left h₂]
            let b : LatchingIndex a'.obj.left :=
              ⟨Over.mk f.hom.left, h₂.trans_eq ha'.symm, SimplexCategory.mono_iff_injective.1 this⟩
            refine (hs₂ a' ha' b).trans ?_
            let e : a ⟶ a'.comp b := ObjectProperty.homMk (Over.homMk (𝟙 _) (by
              change 𝟙 _ ≫ f.hom.left ≫ a'.obj.hom = a.obj.hom
              rw [Category.id_comp, Over.w]))
            refine Eq.trans ?_ (ht₂ _ _ e h₂ (hlt a' ha' b))
            exact ((congrArg (· ≫ _) (D.map_id _)).trans (Category.id_comp _)).symm
          · obtain ⟨rfl, hf⟩ := LatchingIndex.eq_of_len_eq f (le_antisymm hle
              (ha'.trans_le (not_lt.1 h₂)))
            subst hf
            exact (congrArg (· ≫ _) (D.map_id _)).trans (Category.id_comp _)
  obtain ⟨t, ht₁, ht₂⟩ := key n.len
  let c : Cocone (latchingDiagram D n) :=
    { pt := E
      ι :=
        { app a := t a a.property.1
          naturality a a' f := (ht₂ _ _ f _ _).trans (Category.comp_id _).symm } }
  exact ⟨(L n).isColimit.desc c, (L n).isColimit.hom_ext fun a ↦ by
    rw [← Category.assoc, (L n).isColimit.fac]
    exact ht₁ a _⟩

end MathlibExt.CategoryTheory.CosimplicialDGMappingModels
