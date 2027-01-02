/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TreeAssembly

/-!
# Composition of relative assembly steps
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set

namespace MathlibExt.GroupTheory.Shortening.Internal

open Approx

variable {G : Type*} [Group G] {M : Set (Subgroup G)} {A : Subgroup G}

-- Compose the indicated pair of conjugations.
theorem conj_conj (t : G) (E : Subgroup G) :
    (E.map (MulAut.conj t).toMonoidHom).map (MulAut.conj t⁻¹).toMonoidHom = E := by
  have h : (MulAut.conj t⁻¹).toMonoidHom.comp (MulAut.conj t).toMonoidHom = MonoidHom.id G := by
    apply MonoidHom.ext
    intro x
    change t⁻¹ * (t * x * t⁻¹) * (t⁻¹)⁻¹ = x
    group
  rw [Subgroup.map_map, h, Subgroup.map_id]

private theorem pull_generators {t : G} {D E : Subgroup G} {R : Set G}
    (he : Subgroup.closure (R ∪ (D : Set G)) = E.map (MulAut.conj t).toMonoidHom) :
    Subgroup.closure ((MulAut.conj t⁻¹).toMonoidHom '' R) ⊔
      D.map (MulAut.conj t⁻¹).toMonoidHom = E := by
  rw [Subgroup.closure_union, Subgroup.closure_eq] at he
  rw [← MonoidHom.map_closure, ← Subgroup.map_sup, he, conj_conj]

-- Substitute a subordinate step at every mark.
theorem Step.comp (h : Step A M) (R : M → Set (Subgroup G)) (hr : ∀ B : M, Step B.val (R B)) :
    Step A (⋃ B, R B) := by
  have : Finite M := h.finite.to_subtype
  refine ⟨finite_iUnion fun B => (hr B).finite, ?_, ?_, ?_, assembly_union h.assembles R hr⟩
  · intro C hc
    obtain ⟨B, hb⟩ := mem_iUnion.mp hc
    exact ((hr B).sub C hb).trans (h.sub B B.property)
  · intro C hc
    obtain ⟨B, hb⟩ := mem_iUnion.mp hc
    exact (hr B).generated C hb
  · intro E he ha
    obtain ⟨B, hb, t, ht, D, hD, hd, hdb, S, hf, hs⟩ := h.reduces E he ha
    obtain ⟨C, hc, u, hu, F, hF, hfd, hfc, L, hl, hgen⟩ :=
      (hr ⟨B, hb⟩).reduces _ (hD.conj t) hdb
    let c := (MulAut.conj t⁻¹).toMonoidHom
    refine ⟨C, mem_iUnion.mpr ⟨⟨B, hb⟩, hc⟩, u * t, A.mul_mem (h.sub B hb hu) ht,
      F.map c, hF.conj _, ?_, ?_, S ∪ c '' L, hf.union (hl.image _), ?_⟩
    · exact (Subgroup.map_mono hfd).trans ((conj_conj t D).le.trans hd)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change u * t * (t⁻¹ * x * (t⁻¹)⁻¹) * (u * t)⁻¹ ∈ C
      rw [show u * t * (t⁻¹ * x * (t⁻¹)⁻¹) * (u * t)⁻¹ = u * x * u⁻¹ by group]
      exact hfc (Subgroup.mem_map_of_mem _ hx)
    · rw [Subgroup.closure_union, Subgroup.closure_union, Subgroup.closure_eq, sup_assoc,
        pull_generators hgen, ← Subgroup.closure_eq D, ← Subgroup.closure_union]
      exact hs

end MathlibExt.GroupTheory.Shortening.Internal
