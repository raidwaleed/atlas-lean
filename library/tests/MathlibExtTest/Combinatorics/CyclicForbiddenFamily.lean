/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CyclicForbiddenFamily
import MathlibExt.Combinatorics.SimpleGraph.CycleCover

namespace MathlibExt.Combinatorics.ForbiddenFamily

open MathlibExt.Combinatorics.ErdosProblem180Wanted

/-- The empty family is cyclic: the definition does not require a member. -/
example : IsCyclic (∅ : Finset SimpleFiniteGraph) := by
  simp [IsCyclic]

/-- A family is cyclic exactly when every member has a cycle in the sense of
`SimpleGraph.Cycle`: a base vertex together with a closed walk at it that is a cycle. -/
example (𝓕 : Finset SimpleFiniteGraph) :
    IsCyclic 𝓕 ↔
      ∀ F ∈ 𝓕, Nonempty (SimpleGraph.Cycle (SimpleGraph.mk F.Adj ⟨F.symm⟩ ⟨F.loopless⟩)) := by
  refine forall₂_congr fun F _ => ?_
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not]
  exact ⟨fun ⟨v, c, hc⟩ => ⟨⟨v, c, hc⟩⟩, fun ⟨c⟩ => ⟨c.base, c.walk, c.isCycle⟩⟩

/-- The star on two vertices, a single edge, has no cycle, so the family made of it alone is not
cyclic. -/
example : ¬ IsCyclic {starGraph 2} := by
  intro h
  exact h (starGraph 2) (Finset.mem_singleton_self _)
    (SimpleGraph.IsAcyclic.of_card_le_two (by simp))

/-- The triangle `K_3` on `Fin 3`. -/
private abbrev triangle : SimpleFiniteGraph where
  vertNum := 3
  Adj u v := u ≠ v
  symm _ _ h := Ne.symm h
  loopless _ h := h rfl
  decAdj := fun u v => inferInstanceAs (Decidable (u ≠ v))

/-- The family consisting of the triangle alone is cyclic. -/
example : IsCyclic {triangle} := by
  intro F hF hacyc
  rw [Finset.mem_singleton] at hF
  subst hF
  let G : SimpleGraph (Fin 3) := SimpleGraph.mk triangle.Adj ⟨triangle.symm⟩ ⟨triangle.loopless⟩
  have h01 : G.Adj 0 1 := by decide
  have h12 : G.Adj 1 2 := by decide
  have h20 : G.Adj 2 0 := by decide
  refine hacyc (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12
    (SimpleGraph.Walk.cons h20 SimpleGraph.Walk.nil))) ?_
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · simp [SimpleGraph.Walk.isPath_def]
  · simp [SimpleGraph.Walk.edges]

end MathlibExt.Combinatorics.ForbiddenFamily
