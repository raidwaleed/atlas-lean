/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.PairedLine
public import MathlibExt.GroupTheory.Kourovka13Problem12.TreeCut
public import MathlibExt.GroupTheory.Kourovka13Problem12.SplittingStabilizer

/-!
# Tree actions and compatible splittings in the algebra of ends
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u

variable {G : Type u} [Group G]

/- A nonempty finite family of compatible splittings of a finitely generated group
produces a tree action without inversions or a fixed vertex and with finite edge stabilizers. -/
private theorem SplittingSystem.splitsOverFinite [Group.FG G] (S : SplittingSystem G) :
    SplitsOverFinite G := by
  by_cases hp : S.Proper
  · exact S.splits S.discrete hp (S.recovers hp)
  obtain ⟨a, ha⟩ := not_forall.mp hp
  have h := S.isCut a
  by_cases h₁ : ∃ b, b ≠ ⊥ ∧ b < a.val
  · have h₂ : ¬ ∃ c, c ≠ ⊥ ∧ c < a.valᶜ := fun hc => ha (finite_side_stabilizer h₁ hc)
    exact (paired_of_thin h.compl.ne_bot h.compl.ne_top h₂).splits h.compl.ne_bot h.compl.ne_top
  exact (paired_of_thin h.ne_bot h.ne_top h₁).splits h.ne_bot h.ne_top

/- A finitely generated group admits a nontrivial action on a tree with
finite edge stabilizers and no inversions if and only if its algebra of ends has a
nontrivial cut nested with all its translates. -/
theorem splitsOverFinite_iff [Group.FG G] :
    SplitsOverFinite G ↔ Nonempty (FinSplitting G) := by
  refine ⟨SplitsOverFinite.nonempty, ?_⟩
  rintro ⟨s⟩
  let S : SplittingSystem G :=
    ⟨{s}, Set.finite_singleton _, Set.singleton_nonempty _, Set.pairwise_singleton _ _⟩
  exact S.splitsOverFinite

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
