/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.GrovesGroveUnionCounterexample

/-!
# Tests for the counterexample to the grove union conjecture

The theorem `Domains.Biology.Phylogenetics.Groves.groveUnion_counterexample` is used to find a
partition of the union that fails the grove condition, to find a taxon set in two maximal groves of
one database, to refute the three assertions quantified over all taxon types, and to separate
`IsGrove` from a property of families for which union closure and disjointness hold.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (Lemma 3.8 and Proposition 3.9, including its proof)][fischer2011groves] (not read; unverified).
-/

namespace DomainsTest.Biology.Phylogenetics.GrovesGroveUnionCounterexample

open Domains.Biology.Phylogenetics.Groves

private def famA : Finset (Finset ℕ) := {{1, 2, 3}, {1}}

private def famB : Finset (Finset ℕ) := {{1, 4, 5}, {1}}

-- The union fails at a partition that has a cross triple and at least two blocks, and every
-- compatible assignment leaves all of its cross triples unresolved.
example : ∃ π : Finpartition (famA ∪ famB), 2 ≤ π.parts.card ∧ (∃ T, IsCrossTriple π T) ∧
    ∀ P, ¬ IsInformativeFor π P := by
  have h : ¬ IsGrove (famA ∪ famB) := groveUnion_counterexample.2.2.2.1
  simp only [isGrove_iff, groveCondition_iff, not_forall, not_exists] at h
  obtain ⟨π, ⟨T, hT⟩, hP⟩ := h
  refine ⟨π, ?_, ⟨T, hT⟩, hP⟩
  obtain ⟨-, hsub, hcross⟩ := isCrossTriple_iff.mp hT
  by_contra hcard
  -- With at most one block, the block holding `{1}` is the whole union.
  obtain ⟨B, hB, -⟩ := π.exists_mem (a := {1}) (by decide)
  refine hcross B hB (hsub.trans (Finset.biUnion_subset_biUnion_of_subset_left id fun X hX => ?_))
  obtain ⟨C, hC, hXC⟩ := π.exists_mem hX
  exact Finset.card_le_one.mp (by omega) C hC B hB ▸ hXC

-- In the database `{{1,2,3},{1},{1,4,5}}` the taxon set `{1}` lies in two maximal groves, one
-- without `{1,4,5}` and the other without `{1,2,3}`.
example : ∃ S T : Finset (Finset ℕ),
    IsMaximalGrove IsGrove {{1, 2, 3}, {1}, {1, 4, 5}} S ∧
      IsMaximalGrove IsGrove {{1, 2, 3}, {1}, {1, 4, 5}} T ∧
        {1} ∈ S ∧ {1} ∈ T ∧ {1, 4, 5} ∉ S ∧ {1, 2, 3} ∉ T := by
  obtain ⟨hA, hB, -, hAB, -⟩ := groveUnion_counterexample
  refine ⟨famA, famB, isMaximalGrove_iff.mpr ⟨by decide, hA, ?_⟩,
    isMaximalGrove_iff.mpr ⟨by decide, hB, ?_⟩, by decide, by decide, by decide, by decide⟩
  · have key : ∀ X ∈ ({{1, 2, 3}, {1}, {1, 4, 5}} : Finset (Finset ℕ)), X ∉ famA →
        insert X famA = famA ∪ famB := by decide
    exact fun X hX hXA h => hAB (key X hX hXA ▸ h)
  · have key : ∀ X ∈ ({{1, 2, 3}, {1}, {1, 4, 5}} : Finset (Finset ℕ)), X ∉ famB →
        insert X famB = famA ∪ famB := by decide
    exact fun X hX hXB h => hAB (key X hX hXB ▸ h)

-- None of the three assertions of the grove union conjecture holds for all taxon types.
example : ¬ (∀ (α : Type) [DecidableEq α], MaximalGrovesPartition (IsGrove (α := α))) ∧
    ¬ (∀ (α : Type) [DecidableEq α], GroveUnionClosed (IsGrove (α := α))) ∧
      ¬ ∀ (α : Type) [DecidableEq α], MaximalGrovesDisjoint (IsGrove (α := α)) := by
  obtain ⟨-, -, -, -, hpart, hunion, hdisj⟩ := groveUnion_counterexample
  exact ⟨fun h => hpart (h ℕ), fun h => hunion (h ℕ), fun h => hdisj (h ℕ)⟩

-- Union closure and disjointness are not false for every property of families: both hold for
-- "every member is `{1}` or `{1,2,3}`". By the theorem this property is not `IsGrove`.
example : GroveUnionClosed (fun S : Finset (Finset ℕ) => S ⊆ famA) ∧
    MaximalGrovesDisjoint (fun S : Finset (Finset ℕ) => S ⊆ famA) ∧
      (fun S : Finset (Finset ℕ) => S ⊆ famA) ≠ IsGrove := by
  have hclosed : GroveUnionClosed (fun S : Finset (Finset ℕ) => S ⊆ famA) :=
    groveUnionClosed_iff.mpr fun _ _ hS hT _ => Finset.union_subset hS hT
  refine ⟨hclosed, maximalGrovesDisjoint_iff.mpr ?_, fun h => ?_⟩
  · intro D S T hS hT hne
    obtain ⟨hSD, hSA, hSmax⟩ := isMaximalGrove_iff.mp hS
    obtain ⟨hTD, hTA, hTmax⟩ := isMaximalGrove_iff.mp hT
    refine absurd (Finset.Subset.antisymm (fun X hX => ?_) fun X hX => ?_) hne
    · by_contra hXT
      exact hTmax X (hSD hX) hXT (Finset.insert_subset (hSA hX) hTA)
    · by_contra hXS
      exact hSmax X (hTD hX) hXS (Finset.insert_subset (hTA hX) hSA)
  · exact groveUnion_counterexample.2.2.2.2.2.1 (h ▸ hclosed)

end DomainsTest.Biology.Phylogenetics.GrovesGroveUnionCounterexample
