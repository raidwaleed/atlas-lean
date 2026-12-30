/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.GrovesIsGroveIffIsTripartitionGrove

/-!
# Tests for the tripartition characterisation of groves

Every family below has four members, so its discrete partition has four blocks and is not itself
one of the partitions tested by the tripartition condition. The family `pairs` fails only for
partitions into at least three blocks, `chain` is a grove with cross triples, and `singles`
fails already for a split.
-/

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Domains.Biology.Phylogenetics.Groves

namespace DomainsTest.Biology.Phylogenetics.GrovesIsGroveIffIsTripartitionGrove

section NotGrove

variable {α : Type*} [DecidableEq α]

/-- Restricting a binary hierarchy to at most two of its leaves keeps every nonempty subset. -/
private lemma restrict_eq_of_card_le_two {U X : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy U H) (hXU : X ⊆ U) (hX : X.card ≤ 2) :
    (H.image (· ∩ X)).erase ∅ = X.powerset.erase ∅ := by
  ext C
  simp only [mem_erase, mem_image, mem_powerset]
  refine and_congr_right fun hC => ⟨?_, fun hCX => ?_⟩
  · rintro ⟨D, -, rfl⟩
    exact inter_subset_right
  · by_cases hcard : C.card ≤ 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp
        (le_antisymm hcard (card_pos.mpr (nonempty_iff_ne_empty.mpr hC)))
      exact ⟨{x}, hH.2.2.1 x (hXU (singleton_subset_iff.mp hCX)), inter_eq_left.mpr hCX⟩
    · rw [eq_of_subset_of_card_le hCX (by omega)]
      exact ⟨U, hH.1, inter_eq_right.mpr hXU⟩

/-- Taxon sets with at most two members never resolve a triple. -/
private lemma not_isInformativeFor_of_card_le_two {S : Finset (Finset α)}
    (hS : ∀ X ∈ S, X.card ≤ 2) (π : Finpartition S) (P : TopologyAssignment S) :
    ¬ IsInformativeFor π P := by
  intro h
  obtain ⟨⟨x, y, z⟩, hT, hdisp⟩ := isInformativeFor_iff.mp h
  obtain ⟨hcard, hsub, -⟩ := isCrossTriple_iff.mp hT
  dsimp only at hcard hsub
  obtain ⟨hxy, -, hyz⟩ : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact absurd hcard (by simpa using (card_le_two (a := x) (b := z)).trans_lt (by omega) |>.ne)
    · exact absurd hcard (by simpa [Finset.insert_comm x y] using
        (card_le_two (a := y) (b := x)).trans_lt (by omega) |>.ne)
    · exact absurd hcard (by simpa using (card_le_two (a := x) (b := y)).trans_lt (by omega) |>.ne)
  have hsub' : ({x, z} : Finset α) ⊆ S.biUnion id :=
    Subset.trans (by simp [insert_subset_iff]) hsub
  obtain ⟨H, hH, hF⟩ := exists_isBinaryHierarchy_superset (S := S.biUnion id) (F := {{x, z}})
    ⟨x, hsub' (by simp)⟩ (by simpa using hsub') (by simp)
  -- The tree `H` with the cherry `{x, z}` induces the same assignment as any other supertree.
  obtain ⟨K, hK⟩ := P.compatible
  obtain ⟨hK, hKP⟩ := isSupertree_iff.mp hK
  have hHP : IsSupertree P.trees H := isSupertree_iff.mpr ⟨hH, fun X => by
    have hXS : X.val ⊆ S.biUnion id := subset_biUnion_of_mem id X.2
    rw [← hKP X, restrict_eq_of_card_le_two hH hXS (hS X X.2),
      restrict_eq_of_card_le_two hK hXS (hS X X.2)]⟩
  obtain ⟨C, hC, hxC, hyC, hzC⟩ := hdisp H hHP
  rcases hH.2.2.2.1 C hC {x, z} (hF (mem_singleton_self _)) with h | h | h
  · have := h hyC
    simp only [mem_insert, mem_singleton] at this
    exact this.elim (fun e => hxy e.symm) hyz
  · exact hzC (h (by simp))
  · exact disjoint_left.mp h hxC (by simp)

end NotGrove

/-- The three pairs of taxa from `{1,2,3}` and one singleton. -/
private def pairs : Finset (Finset ℕ) := {{1, 2}, {1, 3}, {2, 3}, {1}}

/-- The family `pairs` fails the grove condition for its partition into four blocks. -/
private lemma not_isGrove_pairs : ¬ IsGrove pairs := by
  intro h
  have hT : IsCrossTriple (⊥ : Finpartition pairs) {1, 2, 3} := isCrossTriple_iff.mpr (by decide)
  obtain ⟨P, hP⟩ := groveCondition_iff.mp (isGrove_iff.mp h ⊥) ⟨_, hT⟩
  exact not_isInformativeFor_of_card_le_two (by decide) _ P hP

/-- Every split of `pairs` puts two of the three pairs together, so it has no cross triples. -/
private lemma groveCondition_split_pairs (π : Finpartition pairs) (hπ : π.parts.card = 2) :
    GroveCondition π := by
  refine groveCondition_iff.mpr ?_
  rintro ⟨T, hT⟩
  obtain ⟨-, hsub, hcross⟩ := isCrossTriple_iff.mp hT
  have hcover : ∀ B ∈ π.parts, ∀ X ∈ B, ∀ Y ∈ B, pairs.biUnion id ⊆ X ∪ Y → False :=
    fun B hB X hX Y hY hXY => hcross B hB <| (hsub.trans hXY).trans <|
      union_subset (subset_biUnion_of_mem id hX) (subset_biUnion_of_mem id hY)
  exfalso
  obtain ⟨B, C, -, hBC⟩ := card_eq_two.mp hπ
  have hB : B ∈ π.parts := by simp [hBC]
  have hC : C ∈ π.parts := by simp [hBC]
  have hmem : ∀ X ∈ pairs, X ∈ B ∨ X ∈ C := by
    intro X hX
    obtain ⟨D, hD, hXD⟩ := π.exists_mem hX
    rw [hBC, mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl
    exacts [.inl hXD, .inr hXD]
  rcases hmem {1, 2} (by decide) with h₁ | h₁ <;> rcases hmem {1, 3} (by decide) with h₂ | h₂ <;>
    rcases hmem {2, 3} (by decide) with h₃ | h₃
  · exact hcover B hB _ h₁ _ h₂ (by decide)
  · exact hcover B hB _ h₁ _ h₂ (by decide)
  · exact hcover B hB _ h₁ _ h₃ (by decide)
  · exact hcover C hC _ h₂ _ h₃ (by decide)
  · exact hcover B hB _ h₂ _ h₃ (by decide)
  · exact hcover C hC _ h₁ _ h₃ (by decide)
  · exact hcover C hC _ h₁ _ h₂ (by decide)
  · exact hcover C hC _ h₁ _ h₂ (by decide)

-- `pairs` fails for the partition into four blocks and passes for every split. The theorem
-- therefore yields a partition into exactly three blocks for which it fails: splits alone would
-- not detect that `pairs` is not a grove.
example : ∃ π : Finpartition pairs, π.parts.card = 3 ∧ ¬ GroveCondition π := by
  by_contra hcon
  refine not_isGrove_pairs ((isGrove_iff_isTripartitionGrove pairs).mpr ?_)
  refine isTripartitionGrove_iff.mpr fun π hπ => ?_
  rcases hπ with hπ | hπ
  · exact groveCondition_split_pairs π hπ
  · by_contra h
    exact hcon ⟨π, hπ, h⟩

/-- A four-member family on the taxa `{1,2,3,4}`. -/
private def chain : Finset (Finset ℕ) := {{1, 2, 3}, {2, 3, 4}, {2, 3}, {3, 4}}

/-- For every partition of `chain` into two or three blocks, the assignment induced by the tree
with clusters `{3,4}` and `{2,3,4}` resolves a cross triple if there is one. The members
`{1,2,3}` and `{2,3,4}` force `23|1` and `34|2`, so every supertree displays `24|1` and `34|1`. -/
private lemma isTripartitionGrove_chain : IsTripartitionGrove chain := by
  refine isTripartitionGrove_iff.mpr fun π _ => groveCondition_iff.mpr ?_
  rintro ⟨T, hT⟩
  obtain ⟨H, hH, hsub⟩ := exists_isBinaryHierarchy_superset
    (S := chain.biUnion id) (F := {{3, 4}, {2, 3, 4}}) (by decide) (by decide) (by decide)
  let P : chain → Finset (Finset ℕ) := fun X => (H.image (· ∩ X.val)).erase ∅
  have hP : IsSupertree P H := isSupertree_iff.mpr ⟨hH, fun _ => rfl⟩
  -- Every supertree has a cluster containing `2`, `3` and `4` but not `1`.
  have key : ∀ K, IsSupertree P K → ∃ C ∈ K, 1 ∉ C ∧ 2 ∈ C ∧ 3 ∈ C ∧ 4 ∈ C := by
    intro K hK
    rw [isSupertree_iff] at hK
    have ha : {2, 3} ∈ (K.image (· ∩ {1, 2, 3})).erase ∅ := by
      rw [hK.2 ⟨{1, 2, 3}, by decide⟩]
      exact mem_erase.mpr ⟨by decide, mem_image.mpr ⟨{2, 3, 4}, hsub (by decide), by decide⟩⟩
    have hb : {3, 4} ∈ (K.image (· ∩ {2, 3, 4})).erase ∅ := by
      rw [hK.2 ⟨{2, 3, 4}, by decide⟩]
      exact mem_erase.mpr ⟨by decide, mem_image.mpr ⟨{3, 4}, hsub (by decide), by decide⟩⟩
    obtain ⟨C, hC, hc⟩ := mem_image.mp (mem_of_mem_erase ha)
    obtain ⟨D, hD, hd⟩ := mem_image.mp (mem_of_mem_erase hb)
    simp only [Finset.ext_iff, mem_inter, mem_insert, mem_singleton] at hc hd
    have hc₁ : 1 ∉ C := by simpa using hc 1
    have hc₂ : 2 ∈ C := by simpa using hc 2
    have hc₃ : 3 ∈ C := by simpa using hc 3
    have hd₂ : 2 ∉ D := by simpa using hd 2
    have hd₃ : 3 ∈ D := by simpa using hd 3
    have hd₄ : 4 ∈ D := by simpa using hd 4
    refine ⟨C, hC, hc₁, hc₂, hc₃, ?_⟩
    rcases hK.1.2.2.2.1 C hC D hD with h | h | h
    · exact absurd (h hc₂) hd₂
    · exact h hd₄
    · exact absurd hd₃ (disjoint_left.mp h hc₃)
  refine ⟨⟨P, H, hP⟩, isInformativeFor_iff.mpr ?_⟩
  -- The triples `{1,2,3}` and `{2,3,4}` are members, so only two triples can be cross triples.
  obtain ⟨hcard, hT4, hcross⟩ := isCrossTriple_iff.mp hT
  have hmem : ∀ X ∈ chain, ¬ T ⊆ X := by
    intro X hX hTX
    obtain ⟨B, hB, hXB⟩ := π.exists_mem hX
    exact hcross B hB (hTX.trans (subset_biUnion_of_mem id hXB))
  have hcases : ∀ T' ∈ (chain.biUnion id).powersetCard 3, (∀ X ∈ chain, ¬ T' ⊆ X) →
      T' = {2, 4, 1} ∨ T' = {3, 4, 1} := by decide
  rcases hcases T (mem_powersetCard.mpr ⟨hT4, hcard⟩) hmem with rfl | rfl
  · refine ⟨⟨2, 4, 1⟩, hT, fun K hK => ?_⟩
    obtain ⟨C, hC, h1, h2, -, h4⟩ := key K hK
    exact ⟨C, hC, h2, h4, h1⟩
  · refine ⟨⟨3, 4, 1⟩, hT, fun K hK => ?_⟩
    obtain ⟨C, hC, h1, -, h3, h4⟩ := key K hK
    exact ⟨C, hC, h3, h4, h1⟩

-- The tests on two and three blocks give an informative assignment for the partition of `chain`
-- into four blocks, which has the cross triple `{1,2,4}`.
example : (⊥ : Finpartition chain).parts.card = 4 ∧
    ∃ P, IsInformativeFor (⊥ : Finpartition chain) P := by
  refine ⟨by rw [Finpartition.card_bot]; decide, ?_⟩
  have h := (isGrove_iff_isTripartitionGrove chain).mpr isTripartitionGrove_chain
  exact groveCondition_iff.mp (isGrove_iff.mp h ⊥) ⟨{1, 2, 4}, isCrossTriple_iff.mpr (by decide)⟩

/-- Four singleton taxon sets. -/
private def singles : Finset (Finset ℕ) := {{1}, {2}, {3}, {4}}

/-- The split of `singles` into `{1}, {2}` and `{3}, {4}`. -/
private def singlesSplit : Finpartition singles where
  parts := {{{1}, {2}}, {{3}, {4}}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

-- In the other direction, a single failing split shows that a family is not a grove: `{1,2,3}`
-- is a cross triple of `singlesSplit`, but singletons resolve no triple.
example : ¬ IsGrove singles := by
  intro h
  have hcond : GroveCondition singlesSplit := isTripartitionGrove_iff.mp
    ((isGrove_iff_isTripartitionGrove singles).mp h) singlesSplit (.inl (by decide))
  obtain ⟨P, hP⟩ := groveCondition_iff.mp hcond ⟨{1, 2, 3}, isCrossTriple_iff.mpr (by decide)⟩
  exact not_isInformativeFor_of_card_le_two (by decide) _ P hP

end DomainsTest.Biology.Phylogenetics.GrovesIsGroveIffIsTripartitionGrove
