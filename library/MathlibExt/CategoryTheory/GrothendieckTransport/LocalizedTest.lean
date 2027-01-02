/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.GrothendieckTransport.FibreTest
public import MathlibExt.CategoryTheory.GrothendieckTransport.LocalizationFactor

/-!
# Comparing transports after localization

A localized arrow admitting vertical factorization and cancellation can
be compared to the chosen transport by testing in the destination fibre.
This only needs invertibility of weak comparisons after applying the test.
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite
open CategoryTheory.Localization.Construction

universe u v w t a c

namespace CategoryTheory.Pseudofunctor.Grothendieck

variable {S : Type u} [Category.{v} S] {F : LocallyDiscrete S ⥤ᵖ Cat.{w, t}}
    {W : MorphismProperty (Grothendieck F)} (hw : W.IsInvertedBy (forget F))
    {D : Type a} [Category.{c} D]

local notation "P" => localizedBase hw

private lemma index_map {b : S} (T : F.obj ⟨b⟩ ⥤ D)
    (hT : W.IsInvertedBy (fibreTest T)) {X Y : Grothendieck F}
    (h : W.Q.obj X ⟶ W.Q.obj Y) (g : Y.base ⟶ b) :
    (liftMap (fibreTest T) hT h).unop.f g = P h ≫ g := by
  have step {Y Z : Grothendieck F} (φ : W.Q.obj X ⟶ W.Q.obj Y) (f : Y ⟶ Z) (g : Z.base ⟶ b) :
      (liftMap (fibreTest T) hT (φ ≫ W.Q.map f)).unop.f g =
        (liftMap (fibreTest T) hT φ).unop.f (f.base ≫ g) := by
    rw [liftMap_comp, liftMap_Q]
    rfl
  have step' {Y Z : Grothendieck F} (φ : W.Q.obj X ⟶ W.Q.obj Y) (f : Y ⟶ Z) (g : Z.base ⟶ b) :
      P (φ ≫ W.Q.map f) ≫ g = P φ ≫ f.base ≫ g := by
    rw [localizedBase_comp, localizedBase_Q, Category.assoc]
  induction h using hom_induction_fixed_source with
  | id =>
    rw [liftMap_id, localizedBase_id]
    exact (Category.id_comp g).symm
  | comp_map f φ hφ => rw [step, step', hφ]
  | comp_wInv f hf φ hφ =>
    have hb : IsIso f.base := hw f hf
    obtain ⟨q, rfl⟩ : ∃ q : _ ⟶ b, f.base ≫ q = g :=
      ⟨inv f.base ≫ g, IsIso.hom_inv_id_assoc _ _⟩
    have e : (φ ≫ wInv f hf) ≫ W.Q.map f = φ := by
      rw [Category.assoc, wInv_comp_map_Q, Category.comp_id]
    rw [← step, ← step', e, hφ]

private lemma transport_component {X Y : Grothendieck F} (T : F.obj ⟨Y.base⟩ ⥤ D)
    (hT : W.IsInvertedBy (fibreTest T)) (g : X.base ⟶ Y.base) :
    IsIso ((liftMap (fibreTest T) hT (W.Q.map (X.transportHom g))).unop.φ (𝟙 Y.base)) := by
  rw [liftMap_Q]
  have hi := comparison_transportHom_isIso X g (𝟙 Y.base)
  exact Iso.isIso_hom (T.mapIso (@asIso _ _ _ _ _ hi)).op

variable {X Y : Grothendieck F} (h : W.Q.obj X ⟶ W.Q.obj Y)

private lemma test_iso (T : F.obj ⟨Y.base⟩ ⥤ D)
    (hT : W.IsInvertedBy (fibreTest T))
    (l : W.Q.obj Y ⟶ W.Q.obj (X.transport (P h)))
    (hl : P l = 𝟙 Y.base) (el : h ≫ l = W.Q.map (X.transportHom (P h)))
    (k : W.Q.obj (X.transport (P h)) ⟶ W.Q.obj Y)
    (hk : P k = 𝟙 Y.base) (lk : l ≫ k = 𝟙 _) :
    Nonempty (T.obj (X.transport (P h)).fiber ≅ T.obj Y.fiber) := by
  let Z := X.transport (P h)
  let d := W.Q.map (X.transportHom (P h))
  let i : ((fibreTest T).obj Z).unop.I := 𝟙 Y.base
  let j : ((fibreTest T).obj Y).unop.I := 𝟙 Y.base
  have li : (liftMap (fibreTest T) hT l).unop.f i = j :=
    (index_map hw T hT (X := Y) (Y := Z) l i).trans (by rw [hl]; exact Category.id_comp _)
  have kj : (liftMap (fibreTest T) hT k).unop.f j = i :=
    (index_map hw T hT (X := Z) (Y := Y) k j).trans (by rw [hk]; exact Category.id_comp _)
  have hj : (liftMap (fibreTest T) hT l).unop ≫ (liftMap (fibreTest T) hT h).unop =
      (liftMap (fibreTest T) hT d).unop := by
    rw [← unop_comp, ← liftMap_comp, el]
  have hj' : (liftMap (fibreTest T) hT k).unop ≫ (liftMap (fibreTest T) hT l).unop = 𝟙 _ := by
    rw [← unop_comp, ← liftMap_comp, lk, liftMap_id, unop_id]
  have hd : IsIso ((liftMap (fibreTest T) hT d).unop.φ i) :=
    transport_component (X := X) (Y := Y) T hT _
  have hi := FormalCoproduct.isIso_component_of_retract _ _ _ _ hj hj' i (li ▸ kj)
  have iso : Nonempty (((fibreTest T).obj Z).unop.obj i ≅ ((fibreTest T).obj Y).unop.obj j) :=
    ⟨@asIso _ _ _ _ _ hi ≪≫ eqToIso (congrArg _ li)⟩
  obtain ⟨a⟩ := iso
  let u := Cat.Hom.toNatIso (F.mapId ⟨Y.base⟩)
  exact ⟨(T.mapIso (u.app Z.fiber)).symm ≪≫ a.unop.symm ≪≫
    T.mapIso (u.app Y.fiber)⟩

/-- Suppose weak maps have invertible base and weak vertical comparisons
over all further arrows. If `h` divides the chosen transport by a vertical
map and cancels vertical endomorphisms fixing it, then the target and the
transport have isomorphic images under any target-fibre test whose family
inverts weak maps. -/
public lemma localized_test_iso
    (hv : ∀ ⦃A B : Grothendieck F⦄ (f : A ⟶ B), W f →
      ∀ ⦃b : S⦄ (g : B.base ⟶ b), W (vertical (comparison f g)))
    (he : ∃ l : W.Q.obj Y ⟶ W.Q.obj (X.transport (P h)),
      P l = 𝟙 Y.base ∧ h ≫ l = W.Q.map (X.transportHom (P h)))
    (hc : ∀ u : W.Q.obj Y ⟶ W.Q.obj Y, P u = 𝟙 Y.base → h ≫ u = h → u = 𝟙 _)
    (T : F.obj ⟨Y.base⟩ ⥤ D) (hT : W.IsInvertedBy (fibreTest T)) :
    Nonempty (T.obj (X.transport (P h)).fiber ≅ T.obj Y.fiber) := by
  obtain ⟨l, hl, el⟩ := he
  obtain ⟨k, hk, ek⟩ := localization_factor hw hv (X := X) (Y := Y) h
  apply test_iso hw h T hT l hl el k hk
  apply hc
  · rw [localizedBase_comp, hl, hk]
    exact Category.id_comp _
  · rw [← Category.assoc, el, ← ek]

end CategoryTheory.Pseudofunctor.Grothendieck
