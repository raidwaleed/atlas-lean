/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Amalgam.FreeQuotient

/-! # Tests for lifting a free product through a quotient -/

open MathlibExt Monoid Subgroup

universe u

variable {A B N : Type u} [Group A] [Group B] [Group N]

/-- For the identity quotient the two actual factor images meet trivially. -/
example : (Coprod.inl : A →* Coprod A B).range ⊓ (Coprod.inr : B →* Coprod A B).range = ⊥ := by
  have h := free_quotient_amalgam_bijective (MonoidHom.id (Coprod A B)) (fun x ↦ ⟨x, rfl⟩)
  simpa only [comap_id, MonoidHom.ker_id] using h.1

/-- For projection off an arbitrary group `N`, the intersection is the whole first
factor. The induced isomorphism sends the amalgamated copy of each `n` to `(n, 1)`. -/
example :
    let q := MonoidHom.snd N (Coprod A B)
    let H := (Coprod.inl : A →* Coprod A B).range.comap q
    let K := (Coprod.inr : B →* Coprod A B).range.comap q
    let L : Bool → Subgroup (N × Coprod A B) := fun b ↦ if b then K else H
    let ι : ∀ b, q.ker →* L b := fun b ↦ inclusion (by cases b <;> exact q.ker_le_comap _)
    H ⊓ K = (⊤ : Subgroup N).prod ⊥ ∧ ∃ e : PushoutI ι ≃* N × Coprod A B,
      ∀ n : N, e (PushoutI.base ι ⟨(n, 1), rfl⟩) = (n, 1) := by
  intro q H K L ι
  obtain ⟨hi, hb⟩ := free_quotient_amalgam_bijective q (fun x ↦ ⟨(1, x), rfl⟩)
  refine ⟨hi.trans MonoidHom.ker_snd, MulEquiv.ofBijective _ hb, fun n ↦ ?_⟩
  exact PushoutI.lift_base (φ := ι) (fun b ↦ (L b).subtype) q.ker.subtype (fun _ ↦ rfl)
    ⟨(n, 1), rfl⟩
