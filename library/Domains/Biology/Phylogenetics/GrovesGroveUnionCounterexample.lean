/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.Groves

/-!
# A counterexample to the grove union conjecture

Two groves on natural-number taxa share a taxon set, but their union is not a grove. All three
assertions of the grove union conjecture therefore fail for natural-number taxa.

The conjecture is due to Ané et al. The first counterexample, the one used here, was given by
M. Fischer in 2011 ([arXiv:1104.2562](https://arxiv.org/abs/1104.2562), Conjecture 1.1 and the
proof of Proposition 3.9).

## Main results

* `Domains.Biology.Phylogenetics.Groves.groveUnion_counterexample`: the families
  `{{1,2,3},{1}}` and `{{1,4,5},{1}}` are groves with a common member whose union is not a
  grove; for natural-number taxa the nonempty maximal groves need not partition the database,
  union closure fails, and distinct maximal groves need not be disjoint.

## Proof outline

Each of the two families has a member containing all of its taxa, so no partition of it has a
cross triple. For their union, take the partition into single taxon sets, for which `{2,3,4}` is
a cross triple. A supertree induces on `{1,2,3}` and on `{1,4,5}` the clusters of a rooted binary
tree, which are the whole set, the singletons and one pair. For each of the nine choices of the
two pairs, two explicit supertrees on `{1,2,3,4,5}` inducing these pairs have no rooted triplet on
a cross triple in common. No compatible assignment therefore resolves a cross triple.

Both families are maximal groves in their union: adding the one missing member gives the union.
They are distinct and share `{1}`, so maximal groves are neither disjoint nor the blocks of a
partition of this database.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (Lemma 3.8 and Proposition 3.9, including its proof)][fischer2011groves] (not read; unverified).
-/

namespace Domains.Biology.Phylogenetics.Groves

open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

section General

variable {α : Type*} [DecidableEq α]

/-- A family with a member containing all the others is a grove, as it has no cross triples. -/
private theorem isGrove_of_forall_subset {S : Finset (Finset α)} {X : Finset α} (hX : X ∈ S)
    (h : ∀ Y ∈ S, Y ⊆ X) : IsGrove S := by
  refine isGrove_iff.mpr fun π => groveCondition_iff.mpr ?_
  rintro ⟨T, hT⟩
  obtain ⟨-, hsub, hcross⟩ := isCrossTriple_iff.mp hT
  obtain ⟨B, hB, hXB⟩ := π.exists_mem hX
  exact absurd ((hsub.trans (Finset.biUnion_subset.mpr h)).trans
    (Finset.subset_biUnion_of_mem id hXB)) (hcross B hB)

/-- The nonempty intersections of the clusters in `H` with `X`. -/
private def induced (H : Finset (Finset α)) (X : Finset α) : Finset (Finset α) :=
  (H.image (· ∩ X)).erase ∅

private theorem mem_induced {H : Finset (Finset α)} {X C : Finset α} :
    C ∈ induced H X ↔ C.Nonempty ∧ ∃ D ∈ H, D ∩ X = C := by
  simp [induced, Finset.nonempty_iff_ne_empty]

/-- The clusters induced on a one-element set by a family containing it are that set alone. -/
private theorem induced_singleton {H : Finset (Finset α)} {a : α} (ha : {a} ∈ H) :
    induced H {a} = {{a}} := by
  ext C
  rw [mem_induced, Finset.mem_singleton]
  constructor
  · rintro ⟨hC, D, -, rfl⟩
    exact hC.subset_singleton_iff.mp Finset.inter_subset_right
  · rintro rfl
    exact ⟨Finset.singleton_nonempty a, {a}, ha, Finset.inter_self _⟩

/-- The clusters of the rooted tree on a three-element set `X` whose cherry is `p`. -/
private def cherryTree (X p : Finset α) : Finset (Finset α) :=
  insert X (insert p (X.image ({·})))

/-- A binary hierarchy induces on a set of three of its taxa the clusters of a rooted tree with
one cherry. -/
private theorem exists_induced_eq_cherryTree {S X : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (hXS : X ⊆ S) (hX : X.card = 3) :
    ∃ p ∈ X.powersetCard 2, induced H X = cherryTree X p := by
  obtain ⟨hS, hne, hsing, hlam, hsplit⟩ := hH
  -- The smallest cluster containing `X` splits into two clusters, one with two taxa of `X`.
  have hpair : ∃ p ∈ H, (p ∩ X).card = 2 := by
    obtain ⟨C, hC, hmin⟩ := (H.filter (X ⊆ ·)).exists_min_image Finset.card
      ⟨S, Finset.mem_filter.mpr ⟨hS, hXS⟩⟩
    obtain ⟨hC, hXC⟩ := Finset.mem_filter.mp hC
    have hcard := Finset.card_le_card hXC
    obtain ⟨D₁, h₁, D₂, h₂, hd, hu⟩ := hsplit C hC (by omega)
    have hlt : ∀ D ∈ H, D.card < C.card → (D ∩ X).card < 3 := by
      intro D hD hDC
      by_contra hcon
      have hXD : D ∩ X = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have := hmin D (Finset.mem_filter.mpr ⟨hD, Finset.inter_eq_right.mp hXD⟩)
      omega
    have hsum : D₁.card + D₂.card = C.card := by rw [← hu, Finset.card_union_of_disjoint hd]
    have hpos₁ := (hne D₁ h₁).1.card_pos
    have hpos₂ := (hne D₂ h₂).1.card_pos
    have hc₁ := hlt D₁ h₁ (by omega)
    have hc₂ := hlt D₂ h₂ (by omega)
    have hsumX : (D₁ ∩ X).card + (D₂ ∩ X).card = 3 := by
      rw [← Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_left
        Finset.inter_subset_left), ← Finset.union_inter_distrib_right, hu,
        Finset.inter_eq_right.mpr hXC, hX]
    by_cases h : (D₁ ∩ X).card = 2
    · exact ⟨D₁, h₁, h⟩
    · exact ⟨D₂, h₂, by omega⟩
  obtain ⟨p, hp, hpX⟩ := hpair
  refine ⟨p ∩ X, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hpX⟩, ?_⟩
  ext C
  simp only [mem_induced, cherryTree, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hC, D, hD, rfl⟩
    have hle : (D ∩ X).card ≤ 3 := hX ▸ Finset.card_le_card Finset.inter_subset_right
    have hpos := hC.card_pos
    obtain h | h | h : (D ∩ X).card = 1 ∨ (D ∩ X).card = 2 ∨ (D ∩ X).card = 3 := by omega
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
      refine Or.inr (Or.inr ⟨a, ?_, ha.symm⟩)
      exact Finset.inter_subset_right (ha ▸ Finset.mem_singleton_self a)
    · refine Or.inr (Or.inl ?_)
      rcases hlam D hD p hp with hs | hs | hs
      · exact Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_right hs) (by omega)
      · exact (Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_right hs)
          (by omega)).symm
      · have hcard := Finset.card_le_card (Finset.union_subset
          (Finset.inter_subset_right (s₁ := D) (s₂ := X))
          (Finset.inter_subset_right (s₁ := p) (s₂ := X)))
        rw [Finset.card_union_of_disjoint
          (hs.mono Finset.inter_subset_left Finset.inter_subset_left)] at hcard
        omega
    · exact Or.inl (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
  · rintro (rfl | rfl | ⟨a, ha, rfl⟩)
    · exact ⟨Finset.card_pos.mp (by omega), S, hS, Finset.inter_eq_right.mpr hXS⟩
    · exact ⟨Finset.card_pos.mp (by omega), p, hp, rfl⟩
    · exact ⟨Finset.singleton_nonempty a, {a}, hsing a (hXS ha),
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr ha)⟩

end General

/-- The clusters on `{1,2,3,4,5}` consisting of the whole set, the singletons and `C`, `D`, `E`. -/
private def treeOn (C D E : Finset ℕ) : Finset (Finset ℕ) :=
  {{1, 2, 3, 4, 5}, {1}, {2}, {3}, {4}, {5}, C, D, E}

/-- Two rooted trees on `{1,2,3,4,5}` for each choice of a cherry on `{1,2,3}` and a cherry on
`{1,4,5}`. -/
private def treePairs : List (Finset (Finset ℕ) × Finset (Finset ℕ)) :=
  [(treeOn {2, 4} {3, 5} {2, 3, 4, 5}, treeOn {2, 3} {4, 5} {1, 2, 3}),
    (treeOn {1, 2} {3, 4} {3, 4, 5}, treeOn {2, 4} {2, 4, 5} {1, 2, 4, 5}),
    (treeOn {1, 3} {2, 4} {2, 4, 5}, treeOn {3, 4} {3, 4, 5} {1, 3, 4, 5}),
    (treeOn {1, 4} {3, 5} {2, 3, 5}, treeOn {3, 4} {2, 3, 4} {1, 2, 3, 4}),
    (treeOn {1, 5} {3, 4} {2, 3, 4}, treeOn {3, 5} {2, 3, 5} {1, 2, 3, 5}),
    (treeOn {1, 2} {3, 4} {1, 2, 3, 4}, treeOn {1, 4} {2, 5} {1, 2, 4, 5}),
    (treeOn {1, 2} {3, 5} {1, 2, 3, 5}, treeOn {1, 5} {2, 4} {1, 2, 4, 5}),
    (treeOn {1, 3} {2, 4} {1, 2, 3, 4}, treeOn {1, 4} {3, 5} {1, 3, 4, 5}),
    (treeOn {1, 3} {2, 5} {1, 2, 3, 5}, treeOn {1, 5} {3, 4} {1, 3, 4, 5})]

/-- All the trees in the table are binary. -/
private theorem isBinaryHierarchy_of_mem_treePairs :
    ∀ H ∈ treePairs, IsBinaryHierarchy {1, 2, 3, 4, 5} H.1 ∧
      IsBinaryHierarchy {1, 2, 3, 4, 5} H.2 := by
  unfold IsBinaryHierarchy
  decide +kernel

/-- Every choice of the two cherries is induced by both trees of some pair in the table. -/
private theorem exists_mem_treePairs :
    ∀ p ∈ ({1, 2, 3} : Finset ℕ).powersetCard 2, ∀ q ∈ ({1, 4, 5} : Finset ℕ).powersetCard 2,
      ∃ H ∈ treePairs,
        (induced H.1 {1, 2, 3} = cherryTree {1, 2, 3} p ∧
          induced H.1 {1, 4, 5} = cherryTree {1, 4, 5} q) ∧
        induced H.2 {1, 2, 3} = cherryTree {1, 2, 3} p ∧
          induced H.2 {1, 4, 5} = cherryTree {1, 4, 5} q := by
  decide +kernel

/-- No rooted triplet on three distinct taxa, not all in `{1,2,3}` and not all in `{1,4,5}`, is
displayed by both trees of a pair in the table. -/
private theorem not_both_display_of_mem_treePairs :
    ∀ H ∈ treePairs, ∀ x ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ∀ y ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
      ∀ z ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ({x, y, z} : Finset ℕ).card = 3 →
        ¬ {x, y, z} ⊆ ({1, 2, 3} : Finset ℕ) → ¬ {x, y, z} ⊆ ({1, 4, 5} : Finset ℕ) →
          ¬ ((∃ C ∈ H.1, x ∈ C ∧ y ∈ C ∧ z ∉ C) ∧ ∃ C ∈ H.2, x ∈ C ∧ y ∈ C ∧ z ∉ C) := by
  decide +kernel

/-- The union of the two families is not a grove. -/
private theorem not_isGrove_union :
    ¬ IsGrove ({{1, 2, 3}, {1}} ∪ {{1, 4, 5}, {1}} : Finset (Finset ℕ)) := by
  intro h
  obtain ⟨P, hP⟩ := groveCondition_iff.mp (isGrove_iff.mp h ⊥)
    ⟨{2, 3, 4}, isCrossTriple_iff.mpr (by decide)⟩
  obtain ⟨t, ht, hall⟩ := isInformativeFor_iff.mp hP
  obtain ⟨hcard, hsub, hcross⟩ := isCrossTriple_iff.mp ht
  have htaxa : ({{1, 2, 3}, {1}} ∪ {{1, 4, 5}, {1}} : Finset (Finset ℕ)).biUnion id =
      {1, 2, 3, 4, 5} := by decide
  obtain ⟨H₀, hH₀⟩ := P.compatible
  obtain ⟨hbin, hres⟩ := isSupertree_iff.mp hH₀
  rw [htaxa] at hbin hsub
  obtain ⟨p, hp, hp'⟩ := exists_induced_eq_cherryTree (X := {1, 2, 3}) hbin (by decide) (by decide)
  obtain ⟨q, hq, hq'⟩ := exists_induced_eq_cherryTree (X := {1, 4, 5}) hbin (by decide) (by decide)
  -- A tree inducing the same cherries as `H₀` is a supertree for the assignment.
  have hsuper : ∀ H, IsBinaryHierarchy {1, 2, 3, 4, 5} H →
      induced H {1, 2, 3} = cherryTree {1, 2, 3} p ∧
        induced H {1, 4, 5} = cherryTree {1, 4, 5} q → DisplaysTriplet H t := by
    rintro H hH ⟨h₁, h₂⟩
    refine hall H (isSupertree_iff.mpr ⟨htaxa ▸ hH, fun X => ?_⟩)
    rw [← hres X]
    change induced H X.val = induced H₀ X.val
    obtain ⟨X, hX⟩ := X
    obtain rfl | rfl | rfl : X = {1, 4, 5} ∨ X = {1, 2, 3} ∨ X = {1} := by
      simpa using hX
    · rw [h₂, hq']
    · rw [h₁, hp']
    · rw [induced_singleton (hH.2.2.1 1 (by decide)), induced_singleton (hbin.2.2.1 1 (by decide))]
  obtain ⟨H, hH, h₁, h₂⟩ := exists_mem_treePairs p hp q hq
  obtain ⟨hb₁, hb₂⟩ := isBinaryHierarchy_of_mem_treePairs H hH
  have hnot : ∀ X ∈ ({{1, 2, 3}, {1}} ∪ {{1, 4, 5}, {1}} : Finset (Finset ℕ)),
      ¬ {t.x, t.y, t.z} ⊆ X := by
    intro X hX
    simpa using hcross {X} (by simpa [Finpartition.parts_bot] using hX)
  exact not_both_display_of_mem_treePairs H hH t.x (hsub (by simp)) t.y (hsub (by simp)) t.z
    (hsub (by simp)) hcard (hnot _ (by decide)) (hnot _ (by decide))
    ⟨hsuper _ hb₁ h₁, hsuper _ hb₂ h₂⟩

/-- For natural-number taxa the nonempty maximal groves need not partition the database,
distinct maximal groves need not be disjoint, and union closure fails. In particular, adjoining
`{1}` separately to the one-member families on `{1,2,3}` and `{1,4,5}` gives two groves with
a common member whose union is not a grove. M. Fischer gave this first counterexample in 2011.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Lemma 3.8 and Proposition 3.9, including its proof)][fischer2011groves] (not read; unverified). -/
public theorem groveUnion_counterexample :
    let A : Finset (Finset ℕ) := {{1, 2, 3}, {1}}
    let B : Finset (Finset ℕ) := {{1, 4, 5}, {1}}
    IsGrove A ∧ IsGrove B ∧ (A ∩ B).Nonempty ∧ ¬ IsGrove (A ∪ B) ∧
      ¬ MaximalGrovesPartition (IsGrove (α := ℕ)) ∧ ¬ GroveUnionClosed (IsGrove (α := ℕ)) ∧
      ¬ MaximalGrovesDisjoint (IsGrove (α := ℕ)) := by
  intro A B
  have hA : IsGrove A := isGrove_of_forall_subset (X := {1, 2, 3}) (by decide) (by decide)
  have hB : IsGrove B := isGrove_of_forall_subset (X := {1, 4, 5}) (by decide) (by decide)
  have hne : (A ∩ B).Nonempty := by decide
  have hAB : ¬ IsGrove (A ∪ B) := not_isGrove_union
  have hmaxA : IsMaximalGrove IsGrove (A ∪ B) A := by
    refine isMaximalGrove_iff.mpr ⟨Finset.subset_union_left, hA, ?_⟩
    have key : ∀ X ∈ A ∪ B, X ∉ A → insert X A = A ∪ B := by decide
    exact fun X hX hXA => (key X hX hXA).symm ▸ hAB
  have hmaxB : IsMaximalGrove IsGrove (A ∪ B) B := by
    refine isMaximalGrove_iff.mpr ⟨Finset.subset_union_right, hB, ?_⟩
    have key : ∀ X ∈ A ∪ B, X ∉ B → insert X B = A ∪ B := by decide
    exact fun X hX hXB => (key X hX hXB).symm ▸ hAB
  have hdiff : A ≠ B := by decide
  have hmeet : ¬ Disjoint A B := by decide
  refine ⟨hA, hB, hne, hAB, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨π, hπ⟩ := maximalGrovesPartition_iff.mp h (A ∪ B)
    exact hmeet (π.disjoint ((hπ A).mpr ⟨by decide, hmaxA⟩) ((hπ B).mpr ⟨by decide, hmaxB⟩) hdiff)
  · exact hAB (groveUnionClosed_iff.mp h A B hA hB hne)
  · exact hmeet (maximalGrovesDisjoint_iff.mp h (A ∪ B) A B hmaxA hmaxB hdiff)

end Domains.Biology.Phylogenetics.Groves
