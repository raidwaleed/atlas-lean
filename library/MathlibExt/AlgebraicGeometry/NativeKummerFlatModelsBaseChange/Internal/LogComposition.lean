/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.LogSections
public import MathlibExt.AlgebraicGeometry.EtaleLogNativeCategory

/-!
# Composition of log morphisms on sections

In every category of log schemes with the prescribed operations, pulling a section back along
a composite is pulling back twice, and pulling back along an identity is restriction. A
commuting square of log morphisms in the sense of `EtaleLogDiagrams.Square` is an equality of
composites.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry EtaleLogNativeCategory

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

section BaseChange

private theorem pullbackComp_hom_app_left {C : Type*} [Category* C] [HasPullbacks C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (A : Over Z) :
    ((Over.pullbackComp f g).hom.app A).left ≫ pullback.fst (pullback.snd A.hom g) f ≫
      pullback.fst A.hom g = pullback.fst A.hom (f ≫ g) := by
  simp [Over.pullbackComp, conjugateEquiv_apply_app]

private theorem pullbackId_hom_app_left {C : Type*} [Category* C] [HasPullbacks C] {X : C}
    (A : Over X) :
    ((Over.pullbackId (X := X)).hom.app A).left = pullback.fst A.hom (𝟙 X) := by
  simp [Over.pullbackId, conjugateEquiv_apply_app]

private theorem compositionSite_inv_projection {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : X ⟶ Z) (h : f ≫ g = c) (U : Z.Etale) :
    ((compositionSite f g c h).inv.app U).left ≫ projection f ((etaleBaseChange g).obj U) ≫
      projection g U = projection c U := by
  subst h
  have : (compositionSite f g (f ≫ g) rfl).inv.app U =
      (EtaleBaseChangeCoherence.composition f g).inv.app U := by
    simp [compositionSite]
  rw [this]
  exact pullbackComp_hom_app_left f g ((Scheme.Etale.forget Z).obj U)

private theorem identitySite_hom_left {X : Scheme.{0}} (e : X ⟶ X) (h : e = 𝟙 X) (U : X.Etale) :
    ((identitySite e h).hom.app U).left = projection e U := by
  subst h
  have : (identitySite (𝟙 X) rfl).hom.app U = (EtaleBaseChangeCoherence.identity X).hom.app U := by
    simp [identitySite]
  rw [this]
  exact pullbackId_hom_app_left ((Scheme.Etale.forget X).obj U)

end BaseChange

variable {X Y Z : LogScheme.{0}}

/- Pulling back twice, in terms of the maps of sheaves. -/
private theorem pull_pull (f : EtaleLogSchemes.Hom X Y) (g : EtaleLogSchemes.Hom Y Z)
    {c : X.scheme ⟶ Z.scheme} (hc : f.map ≫ g.map = c) {W : X.scheme.Etale} {V : Y.scheme.Etale}
    {U : Z.scheme.Etale} (a : W.left ⟶ V.left) (b : V.left ⟶ U.left)
    (ha : a ≫ V.hom = W.hom ≫ f.map) (hb : b ≫ U.hom = V.hom ≫ g.map)
    (h : (a ≫ b) ≫ U.hom = W.hom ≫ c) (m : Sections Z U) :
    pull f a ha (pull g b hb m) = (logSheaf X).obj.map (liftEtale c (a ≫ b) h).op
      ((logSheaf X).obj.map ((compositionSite f.map g.map c hc).inv.app U).op
        ((monoidSharp f).hom.app (op ((etaleBaseChange g.map).obj U))
          ((monoidSharp g).hom.app (op U) m))) := by
  have h₁ : (a ≫ (liftEtale g.map b hb).left) ≫ ((etaleBaseChange g.map).obj U).hom =
      W.hom ≫ f.map := by
    rw [Category.assoc, ← ha]
    exact congrArg (a ≫ ·) (MorphismProperty.Over.w (liftEtale g.map b hb))
  refine (pull_map f a ha (liftEtale g.map b hb) ((monoidSharp g).hom.app (op U) m) h₁).trans ?_
  have h₂ : liftEtale c (a ≫ b) h ≫ (compositionSite f.map g.map c hc).inv.app U =
      liftEtale f.map (a ≫ (liftEtale g.map b hb).left) h₁ := by
    apply etaleBaseChange_hom_ext
    apply pullback.hom_ext
    · have e₁ : ((liftEtale c (a ≫ b) h ≫ (compositionSite f.map g.map c hc).inv.app U).left ≫
          projection f.map _) ≫ projection g.map U = a ≫ b := by
        have := (congrArg ((liftEtale c (a ≫ b) h).left ≫ ·)
          (compositionSite_inv_projection f.map g.map c hc U)).trans (liftEtale_projection ..)
        refine Eq.trans ?_ this
        exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
      have e₂ : ((liftEtale f.map (a ≫ (liftEtale g.map b hb).left) h₁).left ≫
          projection f.map _) ≫ projection g.map U = a ≫ b := by
        rw [liftEtale_projection, Category.assoc, liftEtale_projection]
      exact e₁.trans e₂.symm
    · have e₃ (q : W ⟶ (etaleBaseChange f.map).obj ((etaleBaseChange g.map).obj U)) :
          (q.left ≫ projection f.map ((etaleBaseChange g.map).obj U)) ≫
            pullback.snd U.hom g.map = W.hom ≫ f.map :=
        (Category.assoc _ _ _).trans ((congrArg (q.left ≫ ·) pullback.condition).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ f.map) (MorphismProperty.Over.w q))))
      exact (e₃ _).trans (e₃ _).symm
  refine (congrArg (fun q ↦ (logSheaf X).obj.map q.op _) h₂.symm).trans ?_
  exact ConcreteCategory.congr_hom ((logSheaf X).obj.map_comp _ _) _

variable [N : NativeCategoryModel.{0}]

/- Pullback along a composite. -/
theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) {W : X.scheme.Etale} {V : Y.scheme.Etale}
    {U : Z.scheme.Etale} (a : W.left ⟶ V.left) (b : V.left ⟶ U.left)
    (ha : a ≫ V.hom = W.hom ≫ f.map) (hb : b ≫ U.hom = V.hom ≫ g.map)
    (h : (a ≫ b) ≫ U.hom = W.hom ≫ (f ≫ g).map) (m : Sections Z U) :
    pull (f ≫ g) (a ≫ b) h m = pull f a ha (pull g b hb m) := by
  rw [pull_pull f g (N.operations.compose_map f g) a b ha hb h]
  exact congrArg ((logSheaf X).obj.map (liftEtale (f ≫ g).map (a ≫ b) h).op)
    (N.operations.compose_sections f g U m)

/- Pullback along an identity. -/
theorem pull_id (X : LogScheme.{0}) {V U : X.scheme.Etale} (a : V ⟶ U)
    (h : a.left ≫ U.hom = V.hom ≫ EtaleLogSchemes.Hom.map (𝟙 X)) (m : Sections X U) :
    pull (𝟙 X) a.left h m = (logSheaf X).obj.map a.op m := by
  have h₁ : liftEtale (EtaleLogSchemes.Hom.map (𝟙 X)) a.left h ≫
      (identitySite (EtaleLogSchemes.Hom.map (𝟙 X)) (N.operations.identity_map X)).hom.app U =
        a := by
    apply MorphismProperty.Over.Hom.ext
    exact (congrArg ((liftEtale (EtaleLogSchemes.Hom.map (𝟙 X)) a.left h).left ≫ ·)
      (identitySite_hom_left _ (N.operations.identity_map X) U)).trans (liftEtale_projection ..)
  refine (congrArg ((logSheaf X).obj.map (liftEtale (EtaleLogSchemes.Hom.map (𝟙 X)) a.left h).op)
    (N.operations.identity_sections X U m)).trans ?_
  refine Eq.trans ?_ (congrArg (fun q ↦ (logSheaf X).obj.map q.op m) h₁)
  exact (ConcreteCategory.congr_hom ((logSheaf X).obj.map_comp _ _) _).symm

theorem comp_map (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).map = f.map ≫ g.map :=
  (N.operations.compose_map f g).symm

theorem id_map (X : LogScheme.{0}) : EtaleLogSchemes.Hom.map (𝟙 X) = 𝟙 X.scheme :=
  N.operations.identity_map X

/- The map of sections of a composite, over the base change along the composite of the
underlying maps. -/
private def compositeSection {X Y Z : LogScheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.scheme.Etale) (m : Sections Z U) :
    Sections X ((etaleBaseChange (f.map ≫ g.map)).obj U) :=
  (logSheaf X).obj.map ((EtaleBaseChangeCoherence.composition f.map g.map).inv.app U).op
    ((monoidSharp f).hom.app (op ((etaleBaseChange g.map).obj U))
      ((monoidSharp g).hom.app (op U) m))

private theorem pull_comp_eq_map (f : X ⟶ Y) (g : Y ⟶ Z) {W : X.scheme.Etale}
    {U : Z.scheme.Etale} (c : W.left ⟶ U.left) (h : c ≫ U.hom = W.hom ≫ (f ≫ g).map)
    (h' : c ≫ U.hom = W.hom ≫ f.map ≫ g.map) (m : Sections Z U) :
    pull (f ≫ g) c h m =
      (logSheaf X).obj.map (liftEtale (f.map ≫ g.map) c h').op (compositeSection f g U m) := by
  let q : W ⟶ (etaleBaseChange f.map).obj ((etaleBaseChange g.map).obj U) :=
    liftEtale (f.map ≫ g.map) c h' ≫
      (EtaleBaseChangeCoherence.composition f.map g.map).inv.app U
  let a : W.left ⟶ ((etaleBaseChange g.map).obj U).left := q.left ≫ projection f.map _
  have he : (compositionSite f.map g.map (f.map ≫ g.map) rfl).inv.app U =
      (EtaleBaseChangeCoherence.composition f.map g.map).inv.app U := by
    simp [compositionSite]
  have hq : a ≫ projection g.map U = c := by
    refine Eq.trans ?_ (liftEtale_projection (f.map ≫ g.map) c h')
    refine Eq.trans ?_ (congrArg ((liftEtale (f.map ≫ g.map) c h').left ≫ ·)
      (compositionSite_inv_projection f.map g.map _ rfl U))
    rw [he]
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  have ha : a ≫ ((etaleBaseChange g.map).obj U).hom = W.hom ≫ f.map :=
    (Category.assoc _ _ _).trans ((congrArg (q.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.map) (MorphismProperty.Over.w q))))
  have h₂ : (a ≫ projection g.map U) ≫ U.hom = W.hom ≫ (f ≫ g).map := by rw [hq, h]
  have h₂' : (a ≫ projection g.map U) ≫ U.hom = W.hom ≫ f.map ≫ g.map := by rw [hq, h']
  have e₁ : pull (f ≫ g) c h m = pull (f ≫ g) (a ≫ projection g.map U) h₂ m := by
    simp only [hq]
  have e₂ : liftEtale (f.map ≫ g.map) c h' =
      liftEtale (f.map ≫ g.map) (a ≫ projection g.map U) h₂' := by
    simp only [hq]
  rw [e₁, e₂, pull_comp f g a (projection g.map U) ha pullback.condition h₂ m,
    pull_pull f g rfl a (projection g.map U) ha pullback.condition h₂' m, he]
  rfl

omit N in
private theorem eqToIso_hom_projection {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (U : Y.Etale) :
    ((eqToIso (congrArg etaleBaseChange h)).hom.app U).left ≫ projection g U =
      projection f U := by
  subst h
  exact Category.id_comp _

/- A commuting square of log morphisms is an equality of composites. -/
theorem nonempty_square_iff {X Y Z W : LogScheme.{0}} (f : X ⟶ Y) (g : Y ⟶ W) (h : X ⟶ Z)
    (k : Z ⟶ W) : Nonempty (Square f g h k) ↔ f ≫ g = h ≫ k := by
  constructor
  · rintro ⟨S⟩
    have hm : (f ≫ g).map = (h ≫ k).map := by rw [comp_map, comp_map, S.commutes]
    refine hom_ext hm fun V U a e m ↦ ?_
    have e₁ : a ≫ U.hom = V.hom ≫ f.map ≫ g.map := by rw [e, comp_map]
    have e₂ : a ≫ U.hom = V.hom ≫ h.map ≫ k.map := by rw [e, comp_map, S.commutes]
    rw [pull_comp_eq_map f g a _ e₁, pull_comp_eq_map h k a _ e₂]
    refine (congrArg ((logSheaf X).obj.map (liftEtale (f.map ≫ g.map) a e₁).op)
      (S.log_commutes U m)).trans ?_
    refine (ConcreteCategory.congr_hom ((logSheaf X).obj.map_comp _ _) _).symm.trans ?_
    refine congrArg (fun q : V ⟶ _ ↦ (logSheaf X).obj.map q.op (compositeSection h k U m)) ?_
    apply etaleBaseChange_hom_ext
    rw [liftEtale_projection]
    exact (Category.assoc _ _ _).trans
      ((congrArg ((liftEtale (f.map ≫ g.map) a e₁).left ≫ ·)
        (eqToIso_hom_projection S.commutes U)).trans (liftEtale_projection ..))
  · intro e
    have hc : f.map ≫ g.map = h.map ≫ k.map := by rw [← comp_map, ← comp_map, e]
    refine ⟨⟨hc, fun U m ↦ ?_⟩⟩
    let W₀ := (etaleBaseChange (f.map ≫ g.map)).obj U
    let c : W₀.left ⟶ U.left := projection (f.map ≫ g.map) U
    have h₁ : c ≫ U.hom = W₀.hom ≫ f.map ≫ g.map := pullback.condition
    have h₂ : c ≫ U.hom = W₀.hom ≫ h.map ≫ k.map := by rw [h₁, hc]
    have h₁' : c ≫ U.hom = W₀.hom ≫ (f ≫ g).map := by rw [h₁, comp_map]
    have h₂' : c ≫ U.hom = W₀.hom ≫ (h ≫ k).map := by rw [h₂, comp_map]
    have h₃ : pull (f ≫ g) c h₁' m = pull (h ≫ k) c h₂' m := by
      congr 2
    rw [pull_comp_eq_map f g c _ h₁, pull_comp_eq_map h k c _ h₂] at h₃
    have l₁ : liftEtale (f.map ≫ g.map) c h₁ = 𝟙 W₀ := by
      apply etaleBaseChange_hom_ext
      rw [liftEtale_projection]
      exact (Category.id_comp _).symm
    have l₂ : liftEtale (h.map ≫ k.map) c h₂ =
        (eqToIso (congrArg etaleBaseChange hc)).hom.app U := by
      apply etaleBaseChange_hom_ext
      rw [liftEtale_projection]
      exact (eqToIso_hom_projection hc U).symm
    rw [l₁, l₂] at h₃
    refine Eq.trans ?_ h₃
    exact (ConcreteCategory.congr_hom ((logSheaf X).obj.map_id _) _).symm

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
