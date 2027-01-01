/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Localization.Construction
public import MathlibExt.CategoryTheory.GrothendieckTransport.Transport

/-!
# Factoring a localized arrow through transport

The factorization is stable under composition if we allow an arbitrary
further transport. For the inverse of a weak arrow, change the further
base arrow using the base isomorphism, then invert the vertical comparison.
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Localization.Construction

universe u v w t a c

namespace CategoryTheory.Localization.Construction

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {D : Type a} [Category.{c} D]
    (T : C ⥤ D) (hT : W.IsInvertedBy T)

/-- The explicit localization lift of `T` on an arrow between objects of the original category,
with its source and target written as values of `T` (`fac`). -/
@[expose] public noncomputable def liftMap {X Y : C} (h : W.Q.obj X ⟶ W.Q.obj Y) :
    T.obj X ⟶ T.obj Y :=
  eqToHom (CategoryTheory.Functor.congr_obj (fac T hT) X).symm ≫ (lift T hT).map h ≫
    eqToHom (CategoryTheory.Functor.congr_obj (fac T hT) Y)

/-- On a generator the explicit localization lift acts by the original functor. -/
public lemma liftMap_Q {X Y : C} (h : X ⟶ Y) : liftMap T hT (W.Q.map h) = T.map h := by
  have e := CategoryTheory.Functor.congr_hom (fac T hT) h
  rw [CategoryTheory.Functor.comp_map] at e
  simp [liftMap, e]

/-- The formal inverse of a weak arrow is a right inverse. -/
public lemma map_Q_comp_wInv {X Y : C} (h : X ⟶ Y) (hh : W h) :
    W.Q.map h ≫ wInv h hh = 𝟙 _ := by
  rw [← wIso_hom h hh]
  exact (wIso h hh).hom_inv_id

/-- The formal inverse of a weak arrow is a left inverse. -/
public lemma wInv_comp_map_Q {X Y : C} (h : X ⟶ Y) (hh : W h) :
    wInv h hh ≫ W.Q.map h = 𝟙 _ := by
  rw [← wIso_hom h hh]
  exact (wIso h hh).inv_hom_id

/-- The explicit localization lift preserves identities. -/
public lemma liftMap_id (X : C) : liftMap T hT (𝟙 (W.Q.obj X)) = 𝟙 (T.obj X) := by
  simp [liftMap]

/-- The explicit localization lift preserves composition. -/
public lemma liftMap_comp {X Y Z : C} (h : W.Q.obj X ⟶ W.Q.obj Y) (k : W.Q.obj Y ⟶ W.Q.obj Z) :
    liftMap T hT (h ≫ k) = liftMap T hT h ≫ liftMap T hT k := by
  simp [liftMap]

/-- A faithful localization lift is injective on arrows between objects of the original
category. -/
public lemma liftMap_injective [(lift T hT).Faithful] {X Y : C} :
    Function.Injective (liftMap T hT (X := X) (Y := Y)) := fun h k e ↦ by
  apply (lift T hT).map_injective
  simpa only [liftMap, cancel_epi, cancel_mono] using e

/-- A full localization lift is surjective on arrows between objects of the original category. -/
public lemma liftMap_surjective [(lift T hT).Full] {X Y : C} :
    Function.Surjective (liftMap T hT (X := X) (Y := Y)) := fun u ↦ by
  obtain ⟨h, hh⟩ := (lift T hT).map_surjective
    (eqToHom (CategoryTheory.Functor.congr_obj (fac T hT) X) ≫ u ≫
      eqToHom (CategoryTheory.Functor.congr_obj (fac T hT) Y).symm)
  exact ⟨h, by rw [liftMap, hh]; simp⟩

end CategoryTheory.Localization.Construction

namespace CategoryTheory.Pseudofunctor.Grothendieck

variable {S : Type u} [Category.{v} S] {F : LocallyDiscrete S ⥤ᵖ Cat.{w, t}}
    {W : MorphismProperty (Grothendieck F)} (hw : W.IsInvertedBy (forget F))

/-- The base arrow of an arrow of the localization between objects of the Grothendieck category. -/
@[expose] public noncomputable def localizedBase {X Y : Grothendieck F}
    (h : W.Q.obj X ⟶ W.Q.obj Y) : X.base ⟶ Y.base :=
  liftMap (forget F) hw h

local notation "P" => localizedBase hw

/-- The base arrow of the image of an arrow is its base. -/
public lemma localizedBase_Q {X Y : Grothendieck F} (h : X ⟶ Y) : P (W.Q.map h) = h.base :=
  liftMap_Q _ _ _

/-- The base arrow of an identity is an identity. -/
public lemma localizedBase_id (X : Grothendieck F) : P (𝟙 (W.Q.obj X)) = 𝟙 X.base :=
  liftMap_id _ _ _

/-- The base arrow of a composite is the composite of the base arrows. -/
public lemma localizedBase_comp {X Y Z : Grothendieck F} (h : W.Q.obj X ⟶ W.Q.obj Y)
    (k : W.Q.obj Y ⟶ W.Q.obj Z) : P (h ≫ k) = P h ≫ P k :=
  liftMap_comp _ _ _ _

private def Factors {X Y : Grothendieck F} (h : W.Q.obj X ⟶ W.Q.obj Y) : Prop :=
  ∀ ⦃b : S⦄ (g : Y.base ⟶ b),
    ∃ q : X.base ⟶ b, q = P h ≫ g ∧
      ∃ k : W.Q.obj (X.transport q) ⟶ W.Q.obj (Y.transport g),
        P k = 𝟙 b ∧ h ≫ W.Q.map (Y.transportHom g) = W.Q.map (X.transportHom q) ≫ k

private lemma factors_comp {X Y Z : Grothendieck F} {h : W.Q.obj X ⟶ W.Q.obj Y}
    {i : W.Q.obj Y ⟶ W.Q.obj Z} (hh : Factors hw h) (hi : Factors hw i) :
    Factors hw (h ≫ i) := by
  intro b g
  obtain ⟨q, hq, l, hl, ei⟩ := hi g
  obtain ⟨r, hr, k, hk, eh⟩ := hh q
  refine ⟨r, ?_, k ≫ l, ?_, ?_⟩
  · rw [hr, hq, localizedBase_comp, Category.assoc]
  · rw [localizedBase_comp, hk, hl, Category.comp_id]
  · rw [Category.assoc, ei, ← Category.assoc, eh, Category.assoc]

private lemma factors_map {X Y : Grothendieck F} (h : X ⟶ Y) :
    Factors hw (W.Q.map h) := by
  intro b g
  refine ⟨h.base ≫ g, by rw [localizedBase_Q], W.Q.map (vertical (comparison h g)),
    localizedBase_Q hw _, ?_⟩
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact congrArg W.Q.map (transport_square h g)

private lemma factors_id (X : Grothendieck F) : Factors hw (𝟙 (W.Q.obj X)) := by
  rw [← CategoryTheory.Functor.map_id]
  exact factors_map hw (𝟙 X)

variable (hv : ∀ ⦃X Y : Grothendieck F⦄ (h : X ⟶ Y), W h →
    ∀ ⦃b : S⦄ (g : Y.base ⟶ b), W (vertical (comparison h g)))

include hv in
private lemma factors_inv {X Y : Grothendieck F} (h : X ⟶ Y) (hh : W h) :
    Factors hw (wInv h hh) := by
  intro b g
  have hb : IsIso h.base := hw h hh
  obtain ⟨q, rfl⟩ : ∃ q : Y.base ⟶ b, h.base ≫ q = g :=
    ⟨inv h.base ≫ g, IsIso.hom_inv_id_assoc _ _⟩
  have eq := hv h hh q
  refine ⟨q, ?_, wInv _ eq, ?_, ?_⟩
  · rw [← localizedBase_Q hw h, ← Category.assoc, ← localizedBase_comp, wInv_comp_map_Q,
      localizedBase_id, Category.id_comp]
  · have e : P (W.Q.map (vertical (comparison h q))) ≫ P (wInv _ eq) = 𝟙 _ := by
      rw [← localizedBase_comp, map_Q_comp_wInv, localizedBase_id]
    rw [localizedBase_Q] at e
    exact (Category.id_comp _).symm.trans e
  · have : IsIso (W.Q.map h) := W.Q_inverts _ hh
    rw [← cancel_epi (W.Q.map h), ← Category.assoc, map_Q_comp_wInv, Category.id_comp,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp, transport_square,
      CategoryTheory.Functor.map_comp, Category.assoc, map_Q_comp_wInv, Category.comp_id]

include hv in
/-- If weak maps project to isomorphisms and their vertical comparisons
over every further base arrow are weak, any localized arrow factors through
the chosen transport over its projection followed by an arrow over the identity. -/
public lemma localization_factor {X Y : Grothendieck F} (h : W.Q.obj X ⟶ W.Q.obj Y) :
    ∃ k : W.Q.obj (X.transport (P h)) ⟶ W.Q.obj Y,
      P k = 𝟙 Y.base ∧ h = W.Q.map (X.transportHom (P h)) ≫ k := by
  have hh : Factors hw h := by
    induction h using hom_induction_fixed_source with
    | id => exact factors_id hw X
    | comp_map f φ hφ => exact factors_comp hw hφ (factors_map hw f)
    | comp_wInv f hf φ hφ => exact factors_comp hw hφ (factors_inv hw hv f hf)
  obtain ⟨q, hq, k, hk, e⟩ := hh (𝟙 Y.base)
  replace hq : q = P h := hq.trans (Category.comp_id _)
  subst q
  let u : Y.transport (𝟙 Y.base) ⟶ Y :=
    vertical (F := F) (b := Y.base) ((F.mapId ⟨Y.base⟩).hom.toNatTrans.app Y.fiber)
  have hu : Y.transportHom (𝟙 Y.base) ≫ u = 𝟙 Y := transportHom_unit Y
  refine ⟨k ≫ W.Q.map u, ?_, ?_⟩
  · rw [localizedBase_comp, hk, localizedBase_Q]
    exact Category.id_comp _
  · rw [← Category.assoc, ← e, Category.assoc, ← CategoryTheory.Functor.map_comp, hu,
      CategoryTheory.Functor.map_id, Category.comp_id]

end CategoryTheory.Pseudofunctor.Grothendieck
