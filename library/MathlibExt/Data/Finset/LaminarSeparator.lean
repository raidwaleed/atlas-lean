/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Union

/-!
# Separating two sets without crossing a laminar family
-/

@[expose] public section

namespace Finset

/-- Let `F` be a finite family of pairwise nested or disjoint finite sets, and let `A` and `B`
be disjoint. If every member meeting but not containing `A` is disjoint from `B`, some superset
of `A` is disjoint from `B` and is nested with or disjoint from each member of `F`.
Sources: Derived here for the split-compatibility argument in Dong, Fernández-Baca and McMorris,
*Constructing majority-rule supertrees* (2010), Preliminaries, property (CW2). -/
theorem exists_laminar_separator {α : Type*} {F : Finset (Finset α)}
    {A B : Finset α} (hAB : Disjoint A B)
    (lam : ∀ C ∈ F, ∀ E ∈ F, C ⊆ E ∨ E ⊆ C ∨ Disjoint C E)
    (sep : ∀ C ∈ F, ¬ Disjoint C A → ¬ A ⊆ C → Disjoint C B) :
    ∃ D, A ⊆ D ∧ Disjoint D B ∧ ∀ C ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  classical
  let G := F.filter fun C => ¬ Disjoint C A ∧ ¬ A ⊆ C
  let D := A ∪ G.biUnion id
  have inside {E : Finset α} (hE : E ∈ G) : E ⊆ D :=
    (subset_biUnion_of_mem id hE).trans subset_union_right
  refine ⟨D, subset_union_left, disjoint_union_left.mpr ⟨hAB, ?_⟩, ?_⟩
  · simpa only [disjoint_biUnion_left, G, mem_filter, and_imp, id_eq] using sep
  intro C hC
  by_cases ha : A ⊆ C
  · refine Or.inr (Or.inl (union_subset ha (biUnion_subset.mpr ?_)))
    intro E hE
    obtain ⟨hf, hm, hn⟩ := mem_filter.mp hE
    exact (lam E hf C hC).resolve_right fun h =>
      h.elim (fun hc => hn (ha.trans hc)) (fun hd => hm (hd.mono_right ha))
  refine or_iff_not_imp_left.mpr fun hs => Or.inr ?_
  have hm : Disjoint C A :=
    Classical.byContradiction fun h => hs (inside (mem_filter.mpr ⟨hC, h, ha⟩))
  refine disjoint_union_right.mpr ⟨hm, (disjoint_biUnion_right C G id).mpr ?_⟩
  intro E hE
  obtain ⟨hf, hmeet, _⟩ := mem_filter.mp hE
  exact ((lam C hC E hf).resolve_left fun h => hs (h.trans (inside hE))).resolve_left
    fun h => hmeet (hm.mono_left h)

end Finset
