/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.PortedForm
public import MathlibExt.Topology.Annulus.Internal.QuadraticCut
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Moves of reachable isometries

We define elementary isometries, the isometries of isomorphisms and partial swaps of hyperbolic
modules. Reachable isometries stay reachable under composition with isometries of the first two
kinds.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N L P : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup L] [AddCommGroup P]
  {A : Geo X M} {B : Geo X N} {C : Geo X L} {D : Geo X P} {ε : ℤ}

-- The pull-back along a composition.
theorem pull_pull (U : BHom A B) (V : BHom B C) (θ : BHom C C) : pull U (pull V θ) =
    pull (V.comp U) θ := by
  ext x
  simp [pull]

-- The adjoint of a right inverse is a left inverse of the adjoint.
theorem BHom.star_inv {u : BHom B C} {u' : BHom C B} (h : ∀ x, u (u' x) = x) (y : L) :
    u'.star (u.star y) = y :=
  C.ext_dot fun z => by
    rw [BHom.dot_left, BHom.star_star, BHom.dot_left, BHom.star_star, h]

-- A quadratic equivalence on a product, checked on the two components.
theorem qeq_prod {θ θ' χ : BHom (B.prod C) (B.prod C)}
    (h1 : ∀ x, (θ' x).1 = (θ x).1 + (χ x).1 - ε • (χ.star x).1)
    (h2 : ∀ x, (θ' x).2 = (θ x).2 + (χ x).2 - ε • (χ.star x).2) : QEq ε θ θ' :=
  ⟨χ, fun x => Prod.ext (h1 x) (h2 x)⟩

namespace HIso

-- The identity.
@[nolint docBlame]
noncomputable def id (A : Geo X M) : HIso ε A A :=
    ⟨BHom.id _, BHom.id _, fun _ => rfl, fun _ => rfl, .refl _⟩

-- The composition.
@[nolint docBlame]
noncomputable def comp (V : HIso ε B C) (U : HIso ε A B) : HIso ε A C where
  f := V.f.comp U.f
  g := U.g.comp V.g
  f_g x := by simp [U.f_g, V.f_g]
  g_f x := by simp [U.g_f, V.g_f]
  isom := by
    have h := V.isom.pull U.f
    rw [pull_pull] at h
    exact U.isom.trans h

-- The elementary isometry that adds `lam μ` of the first part to the second part.
@[nolint docBlame]
noncomputable def elem (μ : BHom B B) : HIso (-ε) B B where
  f := BHom.blocks (BHom.id B) 0 (lam ε μ) (BHom.id B)
  g := BHom.blocks (BHom.id B) 0 (-lam ε μ) (BHom.id B)
  f_g x := by
    ext
    · simp
    · simp
      abel
  g_f x := by
    ext
    · simp
    · simp
      abel
  isom := ⟨BHom.blocks μ 0 0 0, fun x => by
    ext
    · simp [pull]
      abel
    · simp [pull]⟩

-- The isometry induced by an isomorphism.
@[nolint docBlame]
noncomputable def hmap (u : BHom B C) (u' : BHom C B) (h1 : ∀ x, u (u' x) = x)
    (h2 : ∀ x, u' (u x) = x) :
    HIso ε B C where
  f := BHom.blocks u 0 0 u'.star
  g := BHom.blocks u' 0 0 u.star
  f_g x := by ext <;> simp [h1, BHom.star_inv h1]
  g_f x := by ext <;> simp [h2, BHom.star_inv h2]
  isom := ⟨0, fun x => by ext <;> simp [pull, BHom.star_inv h2]⟩

-- The projection to a part of the basis.
@[nolint docBlame]
noncomputable def proj (B : Geo X N) (S : Set B.ι) : BHom B B :=
    (BHom.incl B S).comp (BHom.incl B S).star

-- The projection to a set of basis vectors is idempotent.
theorem proj_proj (S : Set B.ι) (x : N) : proj B S (proj B S x) = proj B S x := by
  simp only [proj, BHom.comp_apply, BHom.star_incl_incl]

-- The projection to a set of basis vectors is its own adjoint.
@[simp] theorem star_proj (S : Set B.ι) : (proj B S).star = proj B S := rfl

-- The projection fixes the span of the given basis vectors.
theorem proj_incl (S : Set B.ι) (x : S →₀ ℤ) : proj B S (BHom.incl B S x) = BHom.incl B S x := by
  simp only [proj, BHom.comp_apply, BHom.star_incl_incl]

-- The restriction of the coefficients does not change under the projection.
theorem star_incl_proj (S : Set B.ι) (x : N) : (BHom.incl B S).star (proj B S x) =
    (BHom.incl B S).star x := by
  simp only [proj, BHom.comp_apply, BHom.star_incl_incl]

-- The partial swap of the coordinates in `S`.
@[nolint docBlame]
noncomputable def swap (hε : ε * ε = 1) (S : Set B.ι) : HIso (-ε) B B where
  f := BHom.blocks (BHom.id B - proj B S) (proj B S) (-(ε • proj B S)) (BHom.id B - proj B S)
  g := BHom.blocks (BHom.id B - proj B S) (-(ε • proj B S)) (proj B S) (BHom.id B - proj B S)
  f_g x := by
    have hp := proj_proj (B := B) S
    ext
    · simp only [BHom.blocks_apply, BHom.sub_apply, BHom.id_apply, BHom.neg_apply, BHom.zsmul_apply,
        BHom.map_add, BHom.map_sub, BHom.map_neg, BHom.map_zsmul, hp]
      module
    · simp only [BHom.blocks_apply, BHom.sub_apply, BHom.id_apply, BHom.neg_apply, BHom.zsmul_apply,
        BHom.map_add, BHom.map_sub, BHom.map_neg, BHom.map_zsmul, hp, smul_sub, smul_neg, smul_smul,
        hε, one_smul]
      module
  g_f x := by
    have hp := proj_proj (B := B) S
    ext
    · simp only [BHom.blocks_apply, BHom.sub_apply, BHom.id_apply, BHom.neg_apply, BHom.zsmul_apply,
        BHom.map_add, BHom.map_sub, BHom.map_neg, BHom.map_zsmul, hp, smul_sub, smul_neg, smul_smul,
        hε, one_smul]
      module
    · simp only [BHom.blocks_apply, BHom.sub_apply, BHom.id_apply, BHom.neg_apply, BHom.zsmul_apply,
        BHom.map_add, BHom.map_sub, BHom.map_neg, BHom.map_zsmul, hp]
      module
  isom := qeq_prod (χ := BHom.blocks 0 (-proj B S) 0 0) (fun x => by
      have hp := proj_proj (B := B) S
      simp only [pull_apply, hyp_apply, BHom.star_blocks, BHom.blocks_apply, BHom.sub_apply,
        BHom.id_apply, BHom.neg_apply, BHom.zsmul_apply, BHom.map_add, BHom.map_sub, BHom.map_neg,
        BHom.map_zsmul, BHom.star_sub,
        BHom.star_id, BHom.star_neg, BHom.star_zsmul, star_proj, hp, BHom.zero_apply,
        BHom.star_zero, BHom.map_zero, smul_zero, zero_add, add_zero]
      module) fun x => by
      have hp := proj_proj (B := B) S
      simp only [pull_apply, hyp_apply, BHom.star_blocks, BHom.blocks_apply, BHom.sub_apply,
        BHom.id_apply, BHom.neg_apply, BHom.zsmul_apply, BHom.map_add, BHom.map_sub, BHom.map_neg,
        BHom.map_zsmul, BHom.star_sub,
        BHom.star_id, BHom.star_neg, BHom.star_zsmul, star_proj, hp, BHom.zero_apply,
        BHom.star_zero, BHom.map_zero, zero_add, add_zero, smul_neg, neg_smul, neg_neg]
      module

end HIso

private theorem lam_add (θ θ' : BHom A A) : lam ε (θ + θ') = lam ε θ + lam ε θ' := by
  ext x
  simp only [lam_apply, BHom.add_apply, BHom.star_add, smul_add]
  abel

-- The symmetrisation of the zero form.
@[simp] theorem lam_zero : lam ε (0 : BHom A A) = 0 := by
  ext x
  simp

variable {U : HIso (-ε) A B} {T : BHom D D} {π : BHom D B}

-- Isometries that keep the first lagrangian are reachable.
theorem realises_of_preserve (U₀ : HIso (-ε) A B) (hf : ∀ a, (U₀.f (a, 0)).2 = 0)
    (hg : ∀ v, (U₀.g (v, 0)).2 = 0) :
    Realises U₀ (0 : BHom B B) (BHom.id B) := by
  let c : BHom (B.prod A) A := (BHom.fst A A).comp (U₀.g.comp ((BHom.inr B B).comp (-BHom.fst B A)))
  let v : BHom (B.prod A) B :=
    (BHom.fst B B).comp (U₀.f.comp ((BHom.inl A A).comp (BHom.snd B A - c)))
  refine ⟨fun v ξ h => ?_, (BHom.inl B B).comp v + (BHom.inr B B).comp (-BHom.fst B A), fun w η =>
    ⟨?_, ?_⟩⟩
  · simp only [lam_zero, BHom.zero_apply, BHom.star_id, BHom.id_apply] at h
    rw [BHom.id_apply, ← h]
    exact hg v
  · simp
  · have h1 : ∀ a, U₀.f (a, 0) = ((U₀.f (a, 0)).1, 0) := fun a => Prod.ext rfl (hf a)
    have h2 : U₀.g (v (w, η), -w) = U₀.g (v (w, η), 0) + U₀.g (0, -w) := by
      rw [← BHom.map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h3 : (v (w, η), (0 : N)) = U₀.f (η - c (w, η), 0) := by
      rw [h1]
      simp [v]
    have h4 : c (w, η) = (U₀.g (0, -w)).1 := by simp [c]
    simp only [BHom.add_apply, BHom.comp_apply, BHom.inl_apply, BHom.inr_apply, BHom.neg_apply,
      BHom.fst_apply, Prod.mk_add_mk, add_zero, zero_add, BHom.id_apply]
    rw [h2, h3, U₀.g_f, Prod.fst_add, h4]
    simp only [sub_add_cancel]

-- The identity is reachable.
theorem realises_id : Realises (HIso.id A : HIso (-ε) A A) (0 : BHom A A) (BHom.id A) :=
  realises_of_preserve _ (fun _ => rfl) fun _ => rfl

-- Composition with an elementary isometry.
theorem Realises.elem (h : Realises U T π) (μ : BHom B B) :
    Realises ((HIso.elem μ).comp U) (T + pull π μ) π := by
  obtain ⟨h1, Φ, h2⟩ := h
  refine ⟨fun v ξ h3 => ?_, (BHom.blocks (BHom.id D) 0 ((lam ε μ).comp π) (BHom.id B)).comp Φ,
    fun w η => ⟨?_, ?_⟩⟩
  · rw [lam_add, lam_pull, BHom.add_apply, pull_apply] at h3
    have h4 : lam ε T v = π.star (ξ - lam ε μ (π v)) := by
      rw [BHom.map_sub, ← h3]
      abel
    have h5 := h1 v _ h4
    simp only [HIso.comp, HIso.elem, BHom.comp_apply, BHom.blocks_apply, BHom.id_apply,
      BHom.neg_apply, BHom.zero_apply, add_zero]
    rwa [neg_add_eq_sub]
  · obtain ⟨h3, -⟩ := h2 w η
    simp only [BHom.comp_apply, BHom.blocks_apply, BHom.id_apply, BHom.zero_apply, add_zero,
      lam_add, lam_pull, BHom.add_apply, pull_apply, BHom.map_add]
    linear_combination (norm := module) h3
  · obtain ⟨-, h3⟩ := h2 w η
    simp only [HIso.comp, HIso.elem, BHom.comp_apply, BHom.blocks_apply, BHom.id_apply,
      BHom.neg_apply, BHom.zero_apply, add_zero, neg_add_cancel_left]
    exact h3

-- Composition with the isometry of an isomorphism.
theorem Realises.hmap (h : Realises U T π) (u : BHom B C) (u' : BHom C B) (hu1 : ∀ x, u (u' x) = x)
    (hu2 : ∀ x, u' (u x) = x) : Realises ((HIso.hmap u u' hu1 hu2).comp U) T (u.comp π) := by
  obtain ⟨h1, Φ, h2⟩ := h
  refine ⟨fun v ξ h3 => ?_, (BHom.blocks (BHom.id D) 0 0 u'.star).comp Φ, fun w η => ⟨?_, ?_⟩⟩
  · simp only [BHom.star_comp, BHom.comp_apply] at h3
    have h4 := h1 v _ h3
    simp only [HIso.comp, HIso.hmap, BHom.comp_apply, BHom.blocks_apply, BHom.zero_apply, add_zero,
      zero_add, hu2]
    exact h4
  · obtain ⟨h3, -⟩ := h2 w η
    simp only [BHom.comp_apply, BHom.blocks_apply, BHom.id_apply, BHom.zero_apply, add_zero,
      zero_add, BHom.star_comp,
      BHom.star_inv (u := u') (u' := u) hu2]
    exact h3
  · obtain ⟨-, h3⟩ := h2 w η
    simp only [HIso.comp, HIso.hmap, BHom.comp_apply, BHom.blocks_apply, BHom.id_apply,
      BHom.zero_apply, add_zero,
      zero_add, hu2, BHom.star_inv (u := u') (u' := u) hu2]
    exact h3

end MathlibExt.Topology.Annulus.Internal
