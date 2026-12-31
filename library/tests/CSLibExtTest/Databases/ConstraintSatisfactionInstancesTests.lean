/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ConstraintSatisfactionInstances
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Insert

/-!
# Tests for constraint satisfaction instances and their hypergraphs

The instance `chain` has the variables `0, 1, 2`, the domain `{0, 1}`, a constraint on the scope
`(0, 1)` and one on the scope `(1, 1, 2)`, which repeats a variable. The tests check each clause of
`constraintSatisfactionInstance` on it: it is an instance, `0, 1, 0` is a solution and `0, 0, 0` is
not, its size is `20`, and its hyperedges are `{0, 1}` and `{1, 2}`.

They also check that each condition on an instance can fail, that a well-formed instance may have
no solution, that scope order and repetitions do not change the hyperedge, and that changing a
solution of a well-formed instance outside the variables leaves it a solution.
-/

namespace CSLibExtTest.Databases.ConstraintSatisfactionInstances

open Cslib.Databases.ConjunctiveQueries (Assign)
open Cslib.Databases.ConstraintSatisfaction

/-- Variables `0, 1, 2`, domain `{0, 1}`, and the constraints `⟨(0, 1), {01, 10}⟩` and
`⟨(1, 1, 2), {001, 110}⟩`. -/
private def chain : InstanceData :=
  ⟨{0, 1, 2}, {0, 1}, {([0, 1], {[0, 1], [1, 0]}), ([1, 1, 2], {[0, 0, 1], [1, 1, 0]})}⟩

/-! ### The instance predicate -/

private theorem isInstance_chain : constraintSatisfactionInstance.val chain :=
  (constraintSatisfactionInstance.property.1 chain).mpr (by decide)

private theorem wellFormed_chain : WellFormed chain := isInstance_chain

/-- The empty triple is an instance. -/
example : constraintSatisfactionInstance.val ⟨∅, ∅, ∅⟩ :=
  (constraintSatisfactionInstance.property.1 _).mpr (by decide)

/-- An empty scope is not allowed. -/
example : ¬ constraintSatisfactionInstance.val ⟨∅, {0}, {([], {[]})}⟩ := fun h =>
  absurd ((constraintSatisfactionInstance.property.1 _).mp h) (by decide)

/-- A scope may use only the variables of the instance. -/
example : ¬ constraintSatisfactionInstance.val ⟨{0}, {0}, {([0, 1], {[0, 0]})}⟩ := fun h =>
  absurd ((constraintSatisfactionInstance.property.1 _).mp h) (by decide)

/-- A listed tuple has the length of the scope. -/
example : ¬ constraintSatisfactionInstance.val ⟨{0}, {0}, {([0], {[0, 0]})}⟩ := fun h =>
  absurd ((constraintSatisfactionInstance.property.1 _).mp h) (by decide)

/-- A listed tuple has its entries in the domain. -/
example : ¬ constraintSatisfactionInstance.val ⟨{0}, {0}, {([0], {[1]})}⟩ := fun h =>
  absurd ((constraintSatisfactionInstance.property.1 _).mp h) (by decide)

/-- Every variable occurs in the scope of some constraint. -/
example : ¬ constraintSatisfactionInstance.val ⟨{0, 1}, {0}, {([0], {[0]})}⟩ := fun h =>
  absurd ((constraintSatisfactionInstance.property.1 _).mp h) (by decide)

/-! ### Solutions -/

/-- The assignment `0, 1, 0`, with the value `7`, outside the domain, at every other variable. -/
private def solution : Assign := fun v => if v = 1 then 1 else if v ≤ 2 then 0 else 7

private theorem isSolution_chain : IsSolution chain solution :=
  (constraintSatisfactionInstance.property.2.1 chain solution).mpr (by decide)

example : ¬ IsSolution chain fun _ => 0 := fun h =>
  absurd ((constraintSatisfactionInstance.property.2.1 chain _).mp h) (by decide)

/-- An assignment that agrees with a solution of a well-formed instance on its variables is a
solution. -/
private theorem isSolution_congr {I : InstanceData} (hI : WellFormed I) {α β : Assign}
    (h : ∀ v ∈ I.vars, α v = β v) (hα : IsSolution I α) : IsSolution I β := by
  refine ⟨fun v hv => h v hv ▸ hα.1 v hv, fun c hc => ?_⟩
  have hmap : c.1.map β = c.1.map α :=
    List.map_congr_left fun v hv => (h v ((hI.1 c hc).2.1 v hv)).symm
  exact hmap ▸ hα.2 c hc

/-- Extending a solution by zero outside the variables keeps it a solution. -/
example : IsSolution chain fun v => if v ∈ chain.vars then solution v else 0 :=
  isSolution_congr wellFormed_chain (fun _ hv => by simp [hv]) isSolution_chain

/-! ### Sizes -/

example : constraintSize ([1, 1, 2], {[0, 0, 1], [1, 1, 0]}) = 9 :=
  (constraintSatisfactionInstance.property.2.2.1 _).trans (by decide)

example : instanceSize chain = 20 :=
  (constraintSatisfactionInstance.property.2.2.2.1 chain).trans (by decide)

/-! ### The hypergraph -/

private theorem vertexSet_chain : (hypergraph chain wellFormed_chain).vertexSet = {0, 1, 2} := by
  rw [(constraintSatisfactionInstance.property.2.2.2.2.1 chain wellFormed_chain).1]
  simp [chain]

/-- The repeated variable in the scope `(1, 1, 2)` counts once. -/
example : (hypergraph chain wellFormed_chain).edgeSet = {{0, 1}, {1, 2}} := by
  rw [(constraintSatisfactionInstance.property.2.2.2.2.1 chain wellFormed_chain).2]
  ext e
  simp [chain, Set.insert_def]

/-- The scopes `(0, 1)` and `(1, 0, 1)` give the same hyperedge. -/
example : hyperedges ⟨{0, 1}, {0}, {([0, 1], {[0, 0]}), ([1, 0, 1], ∅)}⟩ = {{0, 1}} := by
  have h : {v | v ∈ [0, 1]} = ({0, 1} : Set ℕ) := by ext v; simp
  have h' : {v | v ∈ [1, 0, 1]} = ({0, 1} : Set ℕ) := by ext v; simp +contextual [or_comm]
  ext e
  simp only [hyperedges, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq,
    exists_eq_or_imp, exists_eq_left, h, h', or_self, Set.mem_singleton_iff]

/-! ### The restricted problem -/

/-- The hypergraphs with vertex set `{0, 1, 2}`. -/
private def threeVertices : Set (Hypergraph ℕ) := {H | H.vertexSet = {0, 1, 2}}

example : Csp threeVertices ⟨⟨chain, wellFormed_chain⟩, vertexSet_chain⟩ :=
  (constraintSatisfactionInstance.property.2.2.2.2.2 _ _).mpr ⟨solution, isSolution_chain⟩

/-- One variable `0` and the constraint `⟨(0, 0), {01}⟩`, which no assignment satisfies. -/
private def unsolvable : InstanceData := ⟨{0}, {0, 1}, {([0, 0], {[0, 1]})}⟩

private theorem wellFormed_unsolvable : WellFormed unsolvable :=
  (constraintSatisfactionInstance.property.1 unsolvable).mpr (by decide)

example : ¬ Csp Set.univ ⟨⟨unsolvable, wellFormed_unsolvable⟩, trivial⟩ := by
  rw [constraintSatisfactionInstance.property.2.2.2.2.2]
  rintro ⟨α, -, h⟩
  have h0 := h ([0, 0], {[0, 1]}) (by simp [unsolvable])
  simp only [List.map_cons, List.map_nil, Finset.mem_singleton, List.cons.injEq, and_true] at h0
  omega

end CSLibExtTest.Databases.ConstraintSatisfactionInstances
