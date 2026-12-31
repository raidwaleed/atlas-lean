/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.GlueForms
/-!
# Glued forms with a hyperbolic summand

Adding the same coordinate module to both parts of a glued form, with zero forms and the coordinate
inclusion as ports, adds a hyperbolic summand.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {L N P K Q : Type} [AddCommGroup L] [AddCommGroup N]
  [AddCommGroup P]
  [AddCommGroup K] [AddCommGroup Q] {C : Geo X L} {B : Geo X N} {E : Geo X P} {G : Geo X K}
    {H : Geo X Q} {ε : ℤ}

-- The exchange of the two middle summands.
@[nolint docBlame]
noncomputable def swap4 (A₁ : Geo X L) (A₂ : Geo X K) (A₃ : Geo X P) (A₄ : Geo X Q) :
    BHom ((A₁.prod A₂).prod (A₃.prod A₄)) ((A₁.prod A₃).prod (A₂.prod A₄)) :=
  (BHom.inl _ _).comp ((BHom.inl A₁ A₃).comp ((BHom.fst A₁ A₂).comp (BHom.fst _ _)) +
    (BHom.inr A₁ A₃).comp ((BHom.fst A₃ A₄).comp (BHom.snd _ _))) +
  (BHom.inr _ _).comp ((BHom.inl A₂ A₄).comp ((BHom.snd A₁ A₂).comp (BHom.fst _ _)) +
    (BHom.inr A₂ A₄).comp ((BHom.snd A₃ A₄).comp (BHom.snd _ _)))

-- The value of the exchange of the two inner factors.
theorem swap4_apply (A₁ : Geo X L) (A₂ : Geo X K) (A₃ : Geo X P) (A₄ : Geo X Q)
    (y : (L × K) × (P × Q)) :
    swap4 A₁ A₂ A₃ A₄ y = ((y.1.1, y.2.1), (y.1.2, y.2.2)) := by
  simp [swap4]

-- The value of the adjoint of the exchange of the two inner factors.
theorem star_swap4_apply (A₁ : Geo X L) (A₂ : Geo X K) (A₃ : Geo X P) (A₄ : Geo X Q)
    (z : (L × P) × (K × Q)) :
    (swap4 A₁ A₂ A₃ A₄).star z = ((z.1.1, z.2.1), (z.1.2, z.2.2)) := by
  simp [swap4]

-- Glued forms with a hyperbolic summand.
theorem qiso_glue_aug (α : BHom C C) (j : BHom B C) (T : BHom E E) (π : BHom E B) (ι : BHom H G)
    (hι : ∀ w, ι.star (ι w) = w) :
    QIso ε (glue (BHom.blocks α 0 0 0) (BHom.blocks j 0 0 ι.star) (BHom.blocks T 0 0 0)
      (BHom.blocks π 0 0 ι))
      (osum (glue α j T π) (hyp H)) := by
  refine ⟨swap4 C H E H, (swap4 C H E H).star, fun z => ?_, fun y => ?_, 0, fun y => ?_⟩
  · rw [star_swap4_apply, swap4_apply]
  · rw [swap4_apply, star_swap4_apply]
  · rw [pull_apply, swap4_apply, star_swap4_apply]
    simp only [glue, BHom.blocks_apply, BHom.zero_apply, BHom.comp_apply, osum_apply, hyp_apply, hι,
      BHom.star_zero, smul_zero, sub_zero, add_zero, zero_add, Prod.mk_add_mk]

end MathlibExt.Topology.Annulus.Internal
