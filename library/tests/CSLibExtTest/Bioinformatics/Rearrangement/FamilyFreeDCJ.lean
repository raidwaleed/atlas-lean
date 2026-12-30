/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.FamilyFreeDCJ
import Mathlib.Tactic.NormNum

/-! # Tests for the family-free DCJ similarity -/

namespace CSLibExtTest.Bioinformatics.Rearrangement.FamilyFreeDCJ

open Cslib.Bioinformatics.Rearrangement.FamilyFreeDCJ
open MetaMathlibExt.Complexity.NPComplete.DCJMedian
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
open Cslib.Bioinformatics.Rearrangement.SingleCut (Genome)

/-- The similarity `1` of the single genes of two one-gene genomes. -/
noncomputable def σ₁ : NormalizedSimilarity 1 1 :=
  ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ _ => le_rfl⟩

/-- The one-gene genome without adjacencies: a linear chromosome with a single gene. -/
def singleGene : Genome 1 :=
  ⟨⊥, fun _ _ _ h => h.elim⟩

/-- The matching of the two single genes. -/
def M₁ : Finset (Fin 1 × Fin 1) := {(0, 0)}

theorem isMatching_M₁ : IsMatching σ₁ M₁ := by
  refine ⟨fun p _ => ?_, fun p _ q _ _ => Subsingleton.elim p q,
    fun p _ q _ _ => Subsingleton.elim p q⟩
  simp [σ₁, Subsingleton.elim p.2 0]

-- The two single genes are joined in the gene similarity graph.
example : (geneSimilarityGraph σ₁).Adj (.inl 0) (.inr 0) := by
  simp [σ₁]

-- The matching of the two single genes is maximal, and the empty matching is not.
theorem isMaximalMatching_M₁ : IsMaximalMatching σ₁ M₁ :=
  ⟨isMatching_M₁, fun M' _ _ p _ => by simp [M₁, Subsingleton.elim p (0, 0)]⟩

example : ¬ IsMaximalMatching σ₁ ∅ := fun h => by
  have := h.2 isMatching_M₁ (Finset.empty_subset _)
  simp [M₁] at this

-- Over the graph without edges every extremity is its own component, an odd path with one edge.
private theorem normalizedComponentWeight_bot {m : ℕ} (A B : Genome m) (hA : A.1 = ⊥)
    (hB : B.1 = ⊥) (w : Fin (2 * m) → ℝ) : normalizedComponentWeight A B w = ∑ x, w x / 2 := by
  classical
  obtain ⟨GA, _⟩ := A
  obtain ⟨GB, _⟩ := B
  simp only at hA hB
  subst hA hB
  have hbot : (⊥ ⊔ ⊥ : SimpleGraph (Fin (2 * m))) = ⊥ := bot_sup_eq _
  have hmk : Function.Bijective (⊥ ⊔ ⊥ : SimpleGraph (Fin (2 * m))).connectedComponentMk := by
    refine ⟨fun x y h => ?_, fun K => K.exists_rep⟩
    have := SimpleGraph.ConnectedComponent.exact h
    rw [hbot, SimpleGraph.reachable_bot] at this
    exact this
  let := Fintype.ofFinite (⊥ ⊔ ⊥ : SimpleGraph (Fin (2 * m))).ConnectedComponent
  simp only [normalizedComponentWeight]
  rw [← hmk.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsize : componentSize ⟨⊥, ‹_›⟩ ⟨⊥, ‹_›⟩
      ((⊥ ⊔ ⊥ : SimpleGraph (Fin (2 * m))).connectedComponentMk x) = 1 := by
    unfold componentSize
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ((hmk.1 a.2).trans (hmk.1 b.2).symm)⟩, ⟨⟨x, rfl⟩⟩⟩
  have hcyc : ¬ IsCycleComponent (⊥ : SimpleGraph (Fin (2 * m))) ⊥
      ((⊥ ⊔ ⊥ : SimpleGraph (Fin (2 * m))).connectedComponentMk x) := fun h => by
    obtain ⟨⟨_, h⟩, _⟩ := h x rfl
    exact h
  have hodd : IsOddPathComponent (⊥ : SimpleGraph (Fin (2 * m))) ⊥
      ((⊥ ⊔ ⊥ : SimpleGraph (Fin (2 * m))).connectedComponentMk x) := by
    refine ⟨hcyc, ?_⟩
    have h1 := hsize
    unfold componentSize at h1
    rw [h1]
    exact odd_one
  have hweight : componentWeight ⟨⊥, ‹_›⟩ ⟨⊥, ‹_›⟩ w
      ((⊥ ⊔ ⊥ : SimpleGraph (Fin (2 * m))).connectedComponentMk x) = w x := by
    unfold componentWeight
    rw [Finset.sum_eq_single_of_mem x (by simp)]
    intro y hy hyx
    exact absurd (hmk.1 (Finset.mem_filter.1 hy).2) hyx
  rw [hweight, hsize]
  simp only [hcyc, hodd, ↓reduceIte]
  norm_num

-- Deleting the genes of a one-gene genome that the matching keeps leaves it unchanged here: the
-- reduced genome of the single gene has no adjacencies.
private theorem reducedGenome_singleGene :
    (reducedGenomeA singleGene σ₁ M₁ isMatching_M₁).1 = ⊥ := by
  ext x y
  simp only [reducedGenomeA, deleteGenes, singleGene, SimpleGraph.bot_adj, iff_false, not_and]
  intro hxy hr
  refine hxy (Fin.ext ?_)
  have hc : M₁.card = 1 := rfl
  have hfrom : (SimpleGraph.fromRel fun u v : Fin (2 * 1) =>
      u.val / 2 = v.val / 2 ∧ ∀ j, (matchedPair σ₁ M₁ isMatching_M₁ j).1.val ≠ u.val / 2) =
        ⊥ := by
    ext u v
    simp only [SimpleGraph.fromRel_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h ⟨0, by omega⟩ (by
        have := (matchedPair σ₁ M₁ isMatching_M₁ ⟨0, by omega⟩).1.2; have := u.2; omega)
    · exact h ⟨0, by omega⟩ (by
        have := (matchedPair σ₁ M₁ isMatching_M₁ ⟨0, by omega⟩).1.2; have := v.2; omega)
  rw [hfrom, bot_sup_eq, SimpleGraph.reachable_bot, Fin.mk.injEq] at hr
  have h1 := (matchedPair σ₁ M₁ isMatching_M₁ ⟨x.val / 2, by omega⟩).1.2
  have h2 := (matchedPair σ₁ M₁ isMatching_M₁ ⟨y.val / 2, by omega⟩).1.2
  have hx := x.2
  have hy := y.2
  omega

-- The single gene of `B` is reduced in the same way.
private theorem reducedGenomeB_singleGene :
    (reducedGenomeB singleGene σ₁ M₁ isMatching_M₁).1 = ⊥ := by
  ext x y
  simp only [reducedGenomeB, deleteGenes, singleGene, SimpleGraph.bot_adj, iff_false, not_and]
  intro hxy hr
  refine hxy (Fin.ext ?_)
  have hc : M₁.card = 1 := rfl
  have hfrom : (SimpleGraph.fromRel fun u v : Fin (2 * 1) =>
      u.val / 2 = v.val / 2 ∧ ∀ j, (matchedPair σ₁ M₁ isMatching_M₁ j).2.val ≠ u.val / 2) =
        ⊥ := by
    ext u v
    simp only [SimpleGraph.fromRel_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h ⟨0, by omega⟩ (by
        have := (matchedPair σ₁ M₁ isMatching_M₁ ⟨0, by omega⟩).2.2; have := u.2; omega)
    · exact h ⟨0, by omega⟩ (by
        have := (matchedPair σ₁ M₁ isMatching_M₁ ⟨0, by omega⟩).2.2; have := v.2; omega)
  rw [hfrom, bot_sup_eq, SimpleGraph.reachable_bot, Fin.mk.injEq] at hr
  have h1 := (matchedPair σ₁ M₁ isMatching_M₁ ⟨x.val / 2, by omega⟩).2.2
  have h2 := (matchedPair σ₁ M₁ isMatching_M₁ ⟨y.val / 2, by omega⟩).2.2
  have hx := x.2
  have hy := y.2
  omega

-- Two identical one-gene genomes with similarity `1` have similarity `1`: their weighted adjacency
-- graph has two odd paths with one edge of weight `1` each, contributing `1 / 2` each.
example : ffdcjSimilarityOf singleGene singleGene σ₁ M₁ isMatching_M₁ = 1 := by
  have hc : M₁.card = 1 := rfl
  unfold ffdcjSimilarityOf
  rw [normalizedComponentWeight_bot _ _ reducedGenome_singleGene reducedGenomeB_singleGene]
  simp [extremityWeight, σ₁, hc]

-- So their family-free DCJ similarity is at least `1`.
example : 1 ≤ ffdcjSimilarity singleGene singleGene σ₁ := by
  have hc : M₁.card = 1 := rfl
  refine (le_ffdcjSimilarity_iff _ _ _ _).2 ⟨M₁, isMaximalMatching_M₁, ?_⟩
  unfold ffdcjSimilarityOf
  rw [normalizedComponentWeight_bot _ _ reducedGenome_singleGene reducedGenomeB_singleGene]
  simp [extremityWeight, σ₁, hc]

/-- A linear chromosome of three genes, `0`, `1` and `2`: the head of each gene is adjacent to the
tail of the next one. -/
def threeGenes : SimpleGraph (Fin (2 * 3)) :=
  SimpleGraph.fromRel fun u v => ((u : ℕ), (v : ℕ)) ∈ [(1, 2), (3, 4)]

/-- The first and the last of three genes. -/
def ends : Fin 2 → Fin 3 := fun j => ⟨2 * j.val, by omega⟩

theorem isGenome_threeGenes : IsGenome threeGenes := by
  unfold IsGenome threeGenes
  simp only [SimpleGraph.fromRel_adj]
  decide

theorem ends_injective : Function.Injective ends := by
  decide

-- Deleting the middle gene makes the head of the first gene adjacent to the tail of the last.
example : (deleteGenes threeGenes isGenome_threeGenes ends ends_injective).Adj 1 2 := by
  refine ⟨by decide, ?_⟩
  have h12 : threeGenes.Adj 1 2 := by simp [threeGenes]
  have h34 : threeGenes.Adj 3 4 := by simp [threeGenes]
  refine (SimpleGraph.Adj.reachable (Or.inl h12)).trans
    ((SimpleGraph.Adj.reachable (Or.inr ?_)).trans (SimpleGraph.Adj.reachable (Or.inl h34)))
  simp only [SimpleGraph.fromRel_adj]
  refine ⟨by decide, Or.inl ⟨rfl, ?_⟩⟩
  intro j
  fin_cases j <;> simp [ends]

end CSLibExtTest.Bioinformatics.Rearrangement.FamilyFreeDCJ
