/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.FrameCalculus

/-!
# Pullback of sections along composite maps

The pullback of a sheaf of modules along a composite map, compared with the pullback in two steps
(`cmp`), and the resulting rules for pulled back sections (`pulled_twice`, `pulled_trans`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry GeneralModuleTotalSpaces
open Scheme.Modules Coordinates

namespace Restriction

variable {X Y Z T : Scheme.{0}} (M : X.Modules)

/- Comparison for module pullback over a triangle, on the fixed module. -/
def cmp (h : T ⟶ Y) (g : Y ⟶ X) (p : T ⟶ X) (e : h ≫ g = p) :
    (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj M) ≅
      (Scheme.Modules.pullback p).obj M :=
  (pullbackComp h g).app M ≪≫ (pullbackCongr e).app M

theorem pulled_cmp (g : Y ⟶ X) (s : Γ((Scheme.Modules.pullback g).obj M, ⊤))
    (p : T ⟶ X) (h : T ⟶ Y) (e : h ≫ g = p) :
    pulledSection M g s p h e = (cmp M h g p e).hom.app ⊤ (lp h _ s) := by
  subst p
  exact pulled_eq h g M s

private theorem cmp_assoc (h : T ⟶ Z) (g : Z ⟶ Y) (j : Y ⟶ X)
    (f : T ⟶ Y) (p : Z ⟶ X) (q : T ⟶ X)
    (e₁ : h ≫ g = f) (e₂ : g ≫ j = p) (e₃ : h ≫ p = q) (e₄ : f ≫ j = q) :
    (cmp ((Scheme.Modules.pullback j).obj M) h g f e₁).hom ≫ (cmp M f j q e₄).hom =
    (Scheme.Modules.pullback h).map (cmp M g j p e₂).hom ≫ (cmp M h p q e₃).hom := by
  subst e₁ e₂ e₄
  have he := NatTrans.congr_app (pseudofunctor_associativity h g j) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, eqToHom_app] at he
  change (pullbackComp h g).hom.app ((Scheme.Modules.pullback j).obj M) ≫
    (pullbackComp (h ≫ g) j).hom.app M =
      (Scheme.Modules.pullback h).map ((pullbackComp g j).hom.app M) ≫
        (pullbackComp h (g ≫ j)).hom.app M ≫ (pullbackCongr e₃).hom.app M
  apply (cancel_epi ((Scheme.Modules.pullback h).map ((pullbackComp g j).inv.app M))).mp
  apply (cancel_epi ((pullbackComp h (g ≫ j)).inv.app M)).mp
  rw [he, ← Category.assoc ((Scheme.Modules.pullback h).map _), ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app]

theorem pulled_twice (h : T ⟶ Z) (g : Z ⟶ Y) (j : Y ⟶ X)
    (f : T ⟶ Y) (p : Z ⟶ X) (q : T ⟶ X)
    (e₁ : h ≫ g = f) (e₂ : g ≫ j = p) (e₃ : h ≫ p = q) (e₄ : f ≫ j = q)
    (s : Γ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback j).obj M), ⊤)) :
    (cmp M f j q e₄).hom.app ⊤
        (pulledSection ((Scheme.Modules.pullback j).obj M) g s f h e₁) =
      pulledSection M p ((cmp M g j p e₂).hom.app ⊤ s) q h e₃ := by
  rw [pulled_cmp, pulled_cmp]
  have he := cmp_assoc M h g j f p q e₁ e₂ e₃ e₄
  refine (congrArg (fun a => Scheme.Modules.Hom.app a ⊤ (lp h _ s)) he).trans ?_
  exact congrArg (fun x => (cmp M h p q e₃).hom.app ⊤ x) (lp_map h (cmp M g j p e₂).hom s)

theorem pulled_trans (h : T ⟶ Z) (g : Z ⟶ Y) (j : Y ⟶ X)
    (p : Z ⟶ X) (q : T ⟶ X) (e : g ≫ j = p) (e' : h ≫ p = q)
    (s : Γ((Scheme.Modules.pullback j).obj M, ⊤)) :
    pulledSection M p (pulledSection M j s p g e) q h e' =
      pulledSection M j s q (h ≫ g) (by rw [Category.assoc, e, e']) := by
  subst e
  let t := lp g _ s
  have he : (h ≫ g) ≫ j = q := (Category.assoc _ _ _).trans e'
  have hh := pulled_twice M h g j (h ≫ g) (g ≫ j) q rfl rfl e' he t
  rw [pulled_cmp M j s _ g, ← hh, pulled_cmp, pulled_cmp]
  apply congrArg
  have hc := lp_comp h g ((Scheme.Modules.pullback j).obj M) s
  change ((pullbackComp h g).hom.app _).app ⊤ (lp h _ (lp g _ s)) = _
  rw [← hc]
  exact congrArg (fun a => Scheme.Modules.Hom.app a ⊤ (lp (h ≫ g) _ s))
    ((pullbackComp h g).inv_hom_id_app _)

end Restriction

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
