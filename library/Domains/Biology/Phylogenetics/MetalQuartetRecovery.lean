/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.WeightedSplitRestriction

/-!
**Quartet sums and split lengths.** On an unrooted tree, every edge separating the two
cherries contributes twice its length to the difference between the cross sum and the
within-cherry sum. A perturbation of less than one quarter of this gap cannot change the
minimizing quartet.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
Theorems 3 and 4, four-point comparisons.
-/

public section

open Finset
open _root_.Phylogenetics.Supertree (SplitTree)
open Cslib.Bioinformatics.Phylogenetics.Splits (Compatible)

namespace Domains.Biology.Phylogenetics.MetalQuartetRecovery

private def side {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X) (A : Finset X)
    (x y : X) : ℝ := if x ∈ A ∧ y ∉ A then T.val A else 0

private theorem path_comm {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X) (x y : X) :
    T.pathLength x y = T.pathLength y x := by
  change (∑ A : Finset X, side T A x y) = ∑ A : Finset X, side T A y x
  rw [← Equiv.sum_comp (compl_involutive.toPerm : Equiv.Perm (Finset X)) (fun A ↦ side T A x y)]
  apply sum_congr rfl
  intro A _
  change side T Aᶜ x y = _
  simp [side, T.property.2.2.1, and_comm]

private theorem no_crossing {X : Type} [Fintype X] [DecidableEq X] {A K : Finset X}
    (h : Compatible K A) {a b c d : X} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∉ K)
    (hd : d ∉ K) : (a ∈ A ↔ b ∈ A) ∨ (c ∈ A ↔ d ∈ A) := by
  rcases h with h | h | h | h
  · exact Or.inl (iff_of_false (disjoint_left.mp h ha) (disjoint_left.mp h hb))
  · exact Or.inl (iff_of_true (not_not.mp fun h' ↦ disjoint_left.mp h ha (mem_compl.mpr h'))
      (not_not.mp fun h' ↦ disjoint_left.mp h hb (mem_compl.mpr h')))
  · exact Or.inr (iff_of_false (disjoint_left.mp h (mem_compl.mpr hc))
      (disjoint_left.mp h (mem_compl.mpr hd)))
  · exact Or.inr (iff_of_true (not_not.mp fun h' ↦
      disjoint_left.mp h (mem_compl.mpr hc) (mem_compl.mpr h'))
      (not_not.mp fun h' ↦ disjoint_left.mp h (mem_compl.mpr hd) (mem_compl.mpr h')))

/-- **Two equal cross sums for a split.** Let a positive edge separate $a,b$ from $c,d$.
Then $d_{ac}+d_{bd}=d_{ad}+d_{bc}$ for the tree path distance. Edges crossing the focal
split cannot occur among the tree's positive edges.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 3; split calculation. -/
theorem cross_sums_eq {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X) {K : Finset X}
    (hk : 0 < T.val K) {a b c d : X} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∉ K) (hd : d ∉ K) :
    T.pathLength a c + T.pathLength b d = T.pathLength a d + T.pathLength b c := by
  change (∑ A, side T A a c) + (∑ A, side T A b d) = (∑ A, side T A a d) + ∑ A, side T A b c
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  rcases (T.property.1 A).eq_or_lt with h | h
  · simp [side, ← h]
  · rcases no_crossing (T.property.2.2.2 K A hk h) ha hb hc hd with hmem | hmem
    · simp [side, hmem, add_comm]
    · simp [side, hmem]

private def marks {X : Type} (A : Finset X) (a b c d : X) : Prop :=
  (a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A) ∨ (c ∈ A ∧ d ∈ A ∧ a ∉ A ∧ b ∉ A)

private theorem side_difference {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X)
    {K : Finset X} (hk : 0 < T.val K) {a b c d : X} (ha : a ∈ K) (hb : b ∈ K)
    (hc : c ∉ K) (hd : d ∉ K) (A : Finset X) [Decidable (marks A a b c d)] :
    side T A a c + side T A d b - (side T A a b + side T A d c) =
      if marks A a b c d then T.val A else 0 := by
  rcases (T.property.1 A).eq_or_lt with h | h
  · simp [side, ← h]
  · have hcompat := no_crossing (T.property.2.2.2 K A hk h) ha hb hc hd
    by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;> by_cases h₃ : c ∈ A <;> by_cases h₄ : d ∈ A <;>
      simp_all [side, marks]

/-- **Separation contributed by an edge.** For a positive split of length $w$ separating
$a,b$ from $c,d$, the difference $d_{ac}+d_{bd}-d_{ab}-d_{cd}$ is at least $2w$. This holds
also when several edges restrict to the same quartet split, since all their lengths add.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 3; summation over the edges separating the two pairs, derived here. -/
theorem quartet_gap_of_edge {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X)
    {K : Finset X} (hk : 0 < T.val K) {a b c d : X} (ha : a ∈ K) (hb : b ∈ K)
    (hc : c ∉ K) (hd : d ∉ K) :
    2 * T.val K ≤ T.pathLength a c + T.pathLength b d - (T.pathLength a b + T.pathLength c d) := by
  classical
  rw [path_comm T b d, path_comm T c d]
  change _ ≤ (∑ A, side T A a c) + (∑ A, side T A d b) - ((∑ A, side T A a b) + ∑ A, side T A d c)
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  simp_rw [side_difference T hk ha hb hc hd]
  have hne : K ≠ Kᶜ := fun e ↦ (mem_compl.mp (e ▸ ha : a ∈ Kᶜ)) ha
  have hK : marks K a b c d := Or.inl ⟨ha, hb, hc, hd⟩
  have hK' : marks Kᶜ a b c d := Or.inr ⟨mem_compl.mpr hc, mem_compl.mpr hd,
    fun h ↦ (mem_compl.mp h) ha, fun h ↦ (mem_compl.mp h) hb⟩
  calc
    _ = ∑ A ∈ {K, Kᶜ}, (if marks A a b c d then T.val A else 0) := by
      rw [sum_pair hne, ite_eq_left hK, ite_eq_left hK', T.property.2.2.1, two_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ ↦
      by split_ifs <;> first | exact T.property.1 A | exact le_rfl

/-- **Quartet decisions survive distance errors.** Suppose each corrected entry of an
observed matrix differs by less than $\alpha/4$ from the tree path metric, and an edge of
length greater than $\alpha/2$ separates $a,b$ from $c,d$. The within-cherry sum is strictly
smaller than both cross sums in the observed matrix. The cross sums need not still be equal.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 4. -/
theorem noisy_quartet {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X) (p : X → X → ℝ)
    {α : ℝ} (hα : 0 < α) (herr : ∀ x y, |p x y - T.pathLength x y| < α / 4) {K : Finset X}
    (hk : α < 2 * T.val K) {a b c d : X} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∉ K) (hd : d ∉ K) :
    p a b + p c d < min (p a c + p b d) (p a d + p b c) := by
  have hpos : 0 < T.val K := by linarith
  have hsep := quartet_gap_of_edge T hpos ha hb hc hd
  have hcross := cross_sums_eq T hpos ha hb hc hd
  obtain ⟨_, h₁⟩ := abs_lt.mp (herr a b)
  obtain ⟨_, h₂⟩ := abs_lt.mp (herr c d)
  apply lt_min
  · linarith [(abs_lt.mp (herr a c)).1, (abs_lt.mp (herr b d)).1]
  · linarith [(abs_lt.mp (herr a d)).1, (abs_lt.mp (herr b c)).1]

end Domains.Biology.Phylogenetics.MetalQuartetRecovery
