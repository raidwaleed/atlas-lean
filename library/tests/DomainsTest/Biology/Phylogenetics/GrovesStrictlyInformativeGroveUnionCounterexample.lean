/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.GrovesStrictlyInformativeGroveUnionCounterexample

/-!
# Tests for the union of strictly informative groves

The tests derive the failure of union closure (using the shared-member conjunct directly) and
evaluate the grove and informativeness parts of
`Domains.Biology.Phylogenetics.Groves.strictlyInformativeGroveUnion_counterexample` on partitions
with at least two blocks.
-/

open Finset Domains.Biology.Phylogenetics.Groves

namespace DomainsTest.Biology.Phylogenetics.GrovesStrictlyInformativeGroveUnionCounterexample

private def famA : Finset (Finset ℕ) := {{1, 2, 3}, {2, 3, 4}}

private def famB : Finset (Finset ℕ) := {{1, 2, 3}, {1, 3, 4}}

-- Strictly informative groves sharing a member need not have a strictly informative union.
example : ¬ GroveUnionClosed (IsStrictlyInformativeGrove (α := ℕ)) := fun h =>
  have ⟨hA, hB, hAB, _, hU⟩ := strictlyInformativeGroveUnion_counterexample
  hU (groveUnionClosed_iff.mp h _ _ hA hB hAB)

-- The partitions of `famA` and `famB` into two singleton blocks have informative assignments.
example : (∃ P, IsInformativeFor (⊥ : Finpartition famA) P) ∧
    ∃ P, IsInformativeFor (⊥ : Finpartition famB) P :=
  have ⟨hA, hB, _⟩ := strictlyInformativeGroveUnion_counterexample
  ⟨(isStrictlyInformativeGrove_iff.mp hA).2 ⊥ (by decide),
    (isStrictlyInformativeGrove_iff.mp hB).2 ⊥ (by decide)⟩

-- The partition of the union into three singleton blocks has the cross triple `{1,2,4}`, so the
-- grove condition supplies an informative assignment.
example : ∃ P, IsInformativeFor (⊥ : Finpartition (famA ∪ famB)) P :=
  have ⟨_, _, _, hG, _⟩ := strictlyInformativeGroveUnion_counterexample
  groveCondition_iff.mp (isGrove_iff.mp hG ⊥) ⟨{1, 2, 4}, isCrossTriple_iff.mpr (by decide)⟩

-- Some partition of the union into at least two blocks has no informative assignment. It has no
-- cross triple either, since the union is a grove.
example : ∃ π : Finpartition (famA ∪ famB), 2 ≤ π.parts.card ∧
    (∀ P, ¬ IsInformativeFor π P) ∧ ∀ T, ¬ IsCrossTriple π T := by
  obtain ⟨-, -, -, hG, hU⟩ := strictlyInformativeGroveUnion_counterexample
  by_contra! h
  refine hU (isStrictlyInformativeGrove_iff.mpr ⟨hG, fun π hπ => ?_⟩)
  by_contra! hP
  exact (groveCondition_iff.mp (isGrove_iff.mp hG π) (h π hπ hP)).elim hP

end DomainsTest.Biology.Phylogenetics.GrovesStrictlyInformativeGroveUnionCounterexample
