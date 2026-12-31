/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.SiteTest

/-!
# Nisnevich sheafification of presheaves constant on irreducible schemes

If restriction along every map of irreducible smooth schemes is bijective for a presheaf of
modules, then sheafification does not change its sections over an irreducible scheme.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels

variable {k : Type} [Field k]

/- Restriction along every map of irreducible smooth schemes is bijective. -/
def ConstantOnIrreducibles (L : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ) : Prop :=
  ∀ (Y X : SmoothScheme k) (_ : IrreducibleSpace Y.scheme.left) (_ : IrreducibleSpace X.scheme.left)
    (f : Y ⟶ X), Function.Bijective (L.map f.op)

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] (G₀ : GraphSystem k)
  {L : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ}

/- The unit of Nisnevich sheafification. -/
abbrev unitAt (L : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ) :=
  toSheafify (nisnevichTopology (k := k)) L

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
private lemma etale_overlap {X Y Z : SmoothScheme k} (hX : IrreducibleSpace X.scheme.left)
    (hY : IrreducibleSpace Y.scheme.left) (hZ : IrreducibleSpace Z.scheme.left)
    (f : Y ⟶ X) (g : Z ⟶ X) (hf : Etale f.left) (hg : Etale g.left) :
    (Set.range f.left ∩ Set.range g.left).Nonempty := by
  have ho {W : SmoothScheme k} (h : W ⟶ X) (hh : Etale h.left) : IsOpen (Set.range h.left) :=
    h.left.isOpenMap.isOpen_range
  exact nonempty_preirreducible_inter (ho f hf) (ho g hg) (Set.range_nonempty _)
    (Set.range_nonempty _)

include G₀ in
private theorem unit_injective (hL : ConstantOnIrreducibles L) (X : SmoothScheme k)
    (hX : IrreducibleSpace X.scheme.left) : Function.Injective ((unitAt L).app (op X)) := by
  have := unit_inj L
  intro s t h
  have hs := Presheaf.equalizerSieve_mem (nisnevichTopology (k := k)) (unitAt L) s t h
  obtain ⟨x⟩ := hX.toNonempty
  obtain ⟨W, f, hW, _, hf, _⟩ := cover_point G₀ hs x
  exact (hL W X hW hX f).1 hf

include G₀ in
private theorem unit_surjective (hL : ConstantOnIrreducibles L) (X : SmoothScheme k)
    (hX : IrreducibleSpace X.scheme.left) : Function.Surjective ((unitAt L).app (op X)) := by
  have := unit_surj L
  intro t
  let η := unitAt L
  let F : NisModules (k := k) := (presheafToSheaf _ _).obj L
  have ht := Presheaf.imageSieve_mem (nisnevichTopology (k := k)) (unitAt L) (U := op X) t
  obtain ⟨x⟩ := hX.toNonempty
  -- on each irreducible étale member of the cover, `t` comes from one section of `L` over `X`
  have key (x : X.scheme.left) : ∃ (W : SmoothScheme k) (f : W ⟶ X) (_ : IrreducibleSpace
      W.scheme.left)
      (_ : Etale f.left) (s : L.obj (op X)), x ∈ Set.range f.left ∧
      η.app (op W) (L.map f.op s) = (sheafify _ L).map f.op t := by
    obtain ⟨W, f, hW, he, ⟨p, hp⟩, hx⟩ := cover_point G₀ ht x
    obtain ⟨s, rfl⟩ := (hL W X hW hX f).2 p
    exact ⟨W, f, hW, he, s, hx, hp⟩
  obtain ⟨W₀, f₀, hW₀, he₀, s₀, _, hs₀⟩ := key x
  refine ⟨s₀, ?_⟩
  -- the section does not depend on the member
  have same (x : X.scheme.left) : ∃ (W : SmoothScheme k) (f : W ⟶ X)
      (_ : IrreducibleSpace W.scheme.left) (_ : Etale f.left), x ∈ Set.range f.left ∧
      η.app (op W) (L.map f.op s₀) = (sheafify _ L).map f.op t := by
    obtain ⟨W, f, hW, he, s, hx, hs⟩ := key x
    obtain ⟨V, a, b, hV, hab⟩ := common_test G₀ f f₀ he₀ (etale_overlap hX hW hW₀ f f₀ he he₀)
    have h : s = s₀ := by
      apply (hL V X hV hX (a ≫ f)).1
      apply unit_injective G₀ hL V hV
      have h₁ : η.app (op V) (L.map (a ≫ f).op s) = (sheafify _ L).map (a ≫ f).op t := by
        rw [op_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply, ← hs]
        exact NatTrans.naturality_apply η a.op _
      have h₂ : η.app (op V) (L.map (b ≫ f₀).op s₀) = (sheafify _ L).map (b ≫ f₀).op t := by
        rw [op_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply, ← hs₀]
        exact NatTrans.naturality_apply η b.op _
      rw [← hab] at h₂
      exact h₁.trans h₂.symm
    exact ⟨W, f, hW, he, hx, h ▸ hs⟩
  -- compare on the cover where `t` comes from `L`, and there on irreducible test schemes
  have hF : Presieve.IsSheaf (nisnevichTopology (k := k)) (F.obj ⋙ forget _) :=
    (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose _ (forget _)).obj F).property
  apply (hF.isSeparated _ ht).ext
  rintro Y f ⟨p, hp⟩
  change F.obj.map f.op (η.app (op X) s₀) = F.obj.map f.op t
  apply irred_ext G₀ F
  intro Z hZ g
  obtain ⟨z⟩ := hZ.toNonempty
  obtain ⟨s, hs⟩ := (hL Z X hZ hX (g ≫ f)).2 (L.map g.op p)
  have hst : η.app (op Z) (L.map (g ≫ f).op s) = (sheafify _ L).map (g ≫ f).op t := by
    rw [hs, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (NatTrans.naturality_apply η g.op p).trans (congrArg _ hp)
  obtain ⟨W, f', hW, he, hx, hw⟩ := same ((g ≫ f).left z)
  obtain ⟨V, a, b, hV, hab⟩ := common_test G₀ (g ≫ f) f' he ⟨_, ⟨z, rfl⟩, hx⟩
  have h : s = s₀ := by
    apply (hL V X hV hX (a ≫ g ≫ f)).1
    apply unit_injective G₀ hL V hV
    have h₁ : η.app (op V) (L.map (a ≫ g ≫ f).op s) = (sheafify _ L).map (a ≫ g ≫ f).op t := by
      rw [op_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, ← hst]
      exact NatTrans.naturality_apply η a.op _
    have h₂ : η.app (op V) (L.map (b ≫ f').op s₀) = (sheafify _ L).map (b ≫ f').op t := by
      rw [op_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, ← hw]
      exact NatTrans.naturality_apply η b.op _
    rw [← hab] at h₂
    exact h₁.trans h₂.symm
  subst h
  have h₃ : (sheafify _ L).map (g ≫ f).op (η.app (op X) s) = (sheafify _ L).map (g ≫ f).op t :=
    (NatTrans.naturality_apply η (g ≫ f).op s).symm.trans hst
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h₃
  exact h₃

include G₀ in
/- Sheafification keeps the sections over an irreducible scheme. -/
theorem unit_bijective (hL : ConstantOnIrreducibles L) (X : SmoothScheme k)
    (hX : IrreducibleSpace X.scheme.left) : Function.Bijective ((unitAt L).app (op X)) :=
  ⟨unit_injective G₀ hL X hX, unit_surjective G₀ hL X hX⟩

include G₀ in
/- The sheafification is again constant on irreducible schemes. -/
theorem ConstantOnIrreducibles.sheafify (hL : ConstantOnIrreducibles L) :
    ConstantOnIrreducibles (CategoryTheory.sheafify (nisnevichTopology (k := k)) L) := by
  intro Y X hY hX f
  have h : (CategoryTheory.sheafify _ L).map f.op ∘ (unitAt L).app (op X) =
      (unitAt L).app (op Y) ∘ L.map f.op := by
    funext s
    exact (NatTrans.naturality_apply (unitAt L) f.op s).symm
  refine (Function.Bijective.of_comp_iff _ (unit_bijective G₀ hL X hX)).mp ?_
  rw [h]
  exact (unit_bijective G₀ hL Y hY).comp (hL Y X hY hX f)

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
/- The property passes along isomorphisms of presheaves. -/
theorem ConstantOnIrreducibles.of_iso {L' : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ}
    (hL : ConstantOnIrreducibles L) (e : L ≅ L') : ConstantOnIrreducibles L' := by
  intro Y X hY hX f
  have h : L'.map f.op = e.inv.app (op X) ≫ L.map f.op ≫ e.hom.app (op Y) := by simp
  rw [h]
  have hi (Z) : Function.Bijective (e.inv.app (op Z)) :=
    ConcreteCategory.bijective_of_isIso (e.inv.app (op Z))
  have hh (Z) : Function.Bijective (e.hom.app (op Z)) :=
    ConcreteCategory.bijective_of_isIso (e.hom.app (op Z))
  exact (hh Y).comp ((hL Y X hY hX f).comp (hi X))

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
/- Constant presheaves have the property. -/
theorem constantOnIrreducibles_const (V : ModuleCat.{1} ℤ) :
    ConstantOnIrreducibles ((Functor.const (SmoothScheme k)ᵒᵖ).obj V) :=
  fun _ _ _ _ _ => Function.bijective_id

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
