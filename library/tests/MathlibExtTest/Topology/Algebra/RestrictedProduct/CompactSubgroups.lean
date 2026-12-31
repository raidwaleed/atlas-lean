/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.RestrictedProduct.CompactSubgroups

@[expose] public section

/-!
# Compact subgroups with one, infinitely many, or no restricted coordinates
-/

open Filter RestrictedProduct Set
open scoped RestrictedProduct

namespace RestrictedProductTest

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- A full product tuple need not satisfy the restriction at zero.
example [Finite G] [DiscreteTopology G] (x : ℕ → G) :
    let U := fun i : ℕ => if i = 0 then (⊥ : Subgroup G) else ⊤
    ∃ y : Πʳ i, [G, U i], ⇑y = x := by
  intro U
  have h := (compact_stage_and_piSubgroup (U := U) (fun _ => inferInstance)
    (fun _ => isOpen_discrete _)).2.1 (fun _ => ⊤) {0} (fun _ => (Set.toFinite _).isCompact)
    (by
      intro i hi
      rw [Finset.mem_singleton] at hi
      simp [U, hi])
  have hx : x ∈ (piSubgroup U (fun _ => ⊤)).map coeMonoidHom := by
    rw [h.2.2, Subgroup.pi_top]
    exact Subgroup.mem_top _
  obtain ⟨y, _, hy⟩ := hx
  exact ⟨y, hy⟩

-- A nonempty finite set of discrepancies is allowed in the classification.
example [Finite G] [DiscreteTopology G] :
    let U := fun i : ℕ => if i = 0 then (⊥ : Subgroup G) else ⊤
    Maximal (IsCompact ∘ SetLike.coe) (⊤ : Subgroup (Πʳ i, [G, U i])) := by
  intro U
  apply ((maximal_compact_subgroups (U := U) (fun _ => inferInstance)
    (fun _ => isOpen_discrete _) (.of_forall fun _ => (Set.toFinite _).isCompact)).1 ⊤).mpr
  refine ⟨fun _ => ⊤, fun _ => ⟨(Set.toFinite _).isCompact, fun _ _ _ => le_top⟩,
    (finite_singleton 0).subset ?_, ?_⟩
  · intro i hi
    by_contra h
    exact hi (by simp [U, show i ≠ 0 from h])
  · exact (top_unique fun _ _ _ _ => Subgroup.mem_top _).symm

-- When every restricting subgroup is trivial, the local maximal compact subgroups
-- disagree with it at infinitely many indices.
omit [IsTopologicalGroup G] in
example [Finite G] [DiscreteTopology G] [Nontrivial G]
    (H : Subgroup (Πʳ _i : ℕ, [G, (⊥ : Subgroup G)])) :
    ¬ Maximal (IsCompact ∘ SetLike.coe) H := by
  intro hH
  obtain ⟨K, hK, hfin, -⟩ := (maximal_isCompact_iff_piSubgroup (fun _ => isOpen_discrete _)
    (.of_forall fun _ => (Set.toFinite _).isCompact) H).mp hH
  obtain ⟨i, hi⟩ := (show ∀ᶠ i in cofinite, K i = ⊥ from eventually_cofinite.mpr hfin).exists
  have ht : K i = ⊤ := (hK i).eq_of_le (Set.toFinite _).isCompact le_top
  exact bot_ne_top (hi.symm.trans ht)

example (U : Empty → Subgroup G) :
    ∃! H : Subgroup (Πʳ i, [G, U i]), Maximal (IsCompact ∘ SetLike.coe) H :=
  (maximal_compact_subgroups (U := U) (fun _ => inferInstance) (fun i => isEmptyElim i)
    (.of_forall fun i => isEmptyElim i)).2 inferInstance

end RestrictedProductTest
