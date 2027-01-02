/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.GrovesIsGroveOfIsTwoOverlapGrove

/-!
# Tests for 2-overlap groves being groves

The first example is a path of three taxon sets whose ends share one taxon. The second has four
taxon sets that pairwise share the same two taxa, with a partition into two blocks. A third family
shows that one common taxon does not suffice. A corollary treats tripartition groves.
-/

namespace DomainsTest.Biology.Phylogenetics.GrovesIsGroveOfIsTwoOverlapGrove

open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.Groves
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

/-- A family is a 2-overlap grove if one member shares at least two taxa with each of the others. -/
private lemma isTwoOverlapGrove_of_hub {S : Finset (Finset ℕ)} (C : S)
    (h : ∀ X : S, C ≠ X → 2 ≤ (C.val ∩ X.val).card) : IsTwoOverlapGrove S := by
  refine isTwoOverlapGrove_iff.mpr
    (SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨C, fun X => ?_⟩)
  by_cases hX : C = X
  · rw [hX]
  · exact (twoOverlapGraph_adj.mpr ⟨hX, h X hX⟩).reachable

/-- Three taxon sets, consecutive ones sharing two taxa. The first and the last share only `3`. -/
private def chain : Finset (Finset ℕ) := {{1, 2, 3}, {2, 3, 4}, {3, 4, 5}}

private lemma isGrove_chain : IsGrove chain :=
  isGrove_of_isTwoOverlapGrove (isTwoOverlapGrove_of_hub ⟨{2, 3, 4}, by decide⟩ (by decide))

-- The first and the last member of the chain are not adjacent.
example : ¬ (twoOverlapGraph chain).Adj ⟨{1, 2, 3}, by decide⟩ ⟨{3, 4, 5}, by decide⟩ := by
  rw [twoOverlapGraph_adj]
  decide

/-- The taxa `1`, `2` and `5` form a cross triple of the partition into singletons, so the grove
condition provides an informative assignment for this partition. -/
private lemma exists_isInformativeFor_chain :
    ∃ P, IsInformativeFor (⊥ : Finpartition chain) P :=
  groveCondition_iff.mp (isGrove_iff.mp isGrove_chain ⊥)
    ⟨{1, 2, 5}, isCrossTriple_iff.mpr (by decide)⟩

-- The chain is therefore an informative grove.
example : IsInformativeGrove chain :=
  isInformativeGrove_iff.mpr ⟨isGrove_chain, ⊥, exists_isInformativeFor_chain⟩

/-- Four taxon sets, any two of which share exactly the taxa `1` and `2`. -/
private def star : Finset (Finset ℕ) := {{1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}}

/-- The partition of `star` into two blocks of two taxon sets. -/
private def starPartition : Finpartition star where
  parts := {{{1, 2, 3}, {1, 2, 4}}, {{1, 2, 5}, {1, 2, 6}}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

-- The taxa `3`, `4` and `5` form a cross triple of this partition, but `3`, `4` and `1` do not.
example : IsCrossTriple starPartition {3, 4, 5} ∧ ¬ IsCrossTriple starPartition {3, 4, 1} := by
  simp only [isCrossTriple_iff]
  decide

-- Some assignment resolves a cross triple of this partition.
example : ∃ P, IsInformativeFor starPartition P :=
  groveCondition_iff.mp (isGrove_iff.mp (isGrove_of_isTwoOverlapGrove
    (isTwoOverlapGrove_of_hub ⟨{1, 2, 3}, by decide⟩ (by decide))) starPartition)
    ⟨{3, 4, 5}, isCrossTriple_iff.mpr (by decide)⟩

/-- Two taxon sets sharing one taxon. -/
private def fork : Finset (Finset ℕ) := {{1, 2}, {1, 3}}

/-- Every binary hierarchy on the taxa of `fork` induces all nonempty subsets on each member. -/
private lemma image_inter_erase_fork {H : Finset (Finset ℕ)}
    (hH : IsBinaryHierarchy (fork.biUnion id) H) (X : fork) :
    (H.image (· ∩ X.val)).erase ∅ = X.val.powerset.erase ∅ := by
  have hsmall : ∀ X : fork, X.val ⊆ fork.biUnion id ∧ ∀ E ∈ X.val.powerset.erase ∅,
      E = X.val ∨ ∃ x ∈ X.val, E = {x} := by decide
  ext E
  constructor
  · intro hE
    obtain ⟨hne, hE⟩ := Finset.mem_erase.mp hE
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hE
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro hE
    refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hE).1, Finset.mem_image.mpr ?_⟩
    obtain ⟨hX, hsub⟩ := hsmall X
    rcases hsub E hE with rfl | ⟨x, hx, rfl⟩
    · exact ⟨_, hH.1, Finset.inter_eq_right.mpr hX⟩
    · exact ⟨_, hH.2.2.1 x (hX hx), Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hx)⟩

/-- Every binary hierarchy on the three taxa of `fork` is a supertree of every assignment, so no
assignment resolves the cross triple. -/
private lemma not_isGrove_fork : ¬ IsGrove fork := by
  intro h
  obtain ⟨P, hP⟩ := groveCondition_iff.mp (isGrove_iff.mp h ⊥)
    ⟨{1, 2, 3}, isCrossTriple_iff.mpr (by decide)⟩
  obtain ⟨⟨x, y, z⟩, ht, hforce⟩ := isInformativeFor_iff.mp hP
  obtain ⟨hcard, hsub, -⟩ := isCrossTriple_iff.mp ht
  obtain ⟨K, hK⟩ := P.compatible
  rw [isSupertree_iff] at hK
  -- Some binary hierarchy joins `y` and `z` first, whereas the assignment would force `xy|z`.
  obtain ⟨H, hH, hyz⟩ := exists_isBinaryHierarchy_superset (S := fork.biUnion id) (F := {{y, z}})
    (by decide) (by simpa using (Finset.subset_insert _ _).trans hsub) (by simp)
  obtain ⟨C, hC, hxC, hyC, hzC⟩ := hforce H (isSupertree_iff.mpr ⟨hH, fun X =>
    (image_inter_erase_fork hH X).trans ((image_inter_erase_fork hK.1 X).symm.trans (hK.2 X))⟩)
  rcases hH.2.2.2.1 C hC {y, z} (hyz (Finset.mem_singleton_self _)) with h | h | h
  · have hle : ({x, y, z} : Finset ℕ).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (h hxC)]
      exact Finset.card_le_two
    exact absurd hcard (by lia)
  · exact hzC (h (by simp))
  · exact Finset.disjoint_left.mp h hyC (by simp)

-- One common taxon does not suffice: `fork` is not a grove, hence not a 2-overlap grove.
example : ¬ IsGrove fork ∧ ¬ IsTwoOverlapGrove fork :=
  ⟨not_isGrove_fork, fun h => not_isGrove_fork (isGrove_of_isTwoOverlapGrove h)⟩

-- Every 2-overlap grove is a tripartition grove.
example {α : Type*} [DecidableEq α] {S : Finset (Finset α)} (hS : IsTwoOverlapGrove S) :
    IsTripartitionGrove S :=
  isTripartitionGrove_iff.mpr fun π _ => isGrove_iff.mp (isGrove_of_isTwoOverlapGrove hS) π

end DomainsTest.Biology.Phylogenetics.GrovesIsGroveOfIsTwoOverlapGrove
