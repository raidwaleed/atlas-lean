/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TopologicalSort
public import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# Functional determination in a structured belief network

A structured belief network is a finite directed acyclic graph together with a set `F` of nodes
designated as deterministic functions of their parents. Here the graph is a directed adjacency
graph `g` (`Cslib.Algorithms.Lean.DirectedAdjacency`), acyclic in the sense of
`Cslib.Algorithms.Lean.TopologicalSort.IsAcyclic`, and the parents of a node `v` are the nodes
`u` with an edge `u → v`, the finset `Digraph.parentsOf` of the digraph `g.toDigraph`.

For an observed set `Z`, the set `determined g hg F Z` of nodes determined by `Z` is defined by
recursion along the parent relation, which is well founded because the graph is acyclic: a node
`v` is determined if and only if `v ∈ Z`, or `v ∈ F` and every parent of `v` is determined
(`mem_determined`). Every node of `F` without parents is determined, also when `Z` is empty.

## Main definitions

* `determined`: the nodes determined by an observed set.

## Main results

* `isAcyclic_toDigraph`: the digraph of an acyclic directed adjacency graph has no directed cycle.
* `mem_determined`: the defining recursion of `determined`.

## References

* R. D. Shachter, *Bayes-Ball: The Rational Pastime (for Determining Irrelevance and Requisite
  Information in Belief Networks and Influence Diagrams)*, UAI 1998, §§2.1 and 2.2,
  pp. 480–481 (not read; unverified).
* D. Geiger, T. Verma and J. Pearl, *Identifying Independence in Bayesian Networks*, Networks 20
  (1990), §4, first definition, p. 516 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

open Cslib.Algorithms.Lean

variable {V : Type*}

-- Adjacency in the digraph of a directed adjacency graph is membership in an adjacency list.
instance instDecidableRelAdjToDigraph [DecidableEq V] (g : DirectedAdjacency V) :
    DecidableRel g.toDigraph.Adj :=
  fun s t => inferInstanceAs (Decidable (t ∈ g.adjacency s))

theorem isAcyclic_toDigraph (g : DirectedAdjacency V) (hg : TopologicalSort.IsAcyclic g) :
    g.toDigraph.IsAcyclic := by
  classical
  intro v hv
  obtain ⟨c, hne, hnd, hadj⟩ :=
    Digraph.exists_cycle_of_not_isAcyclic (G := g.toDigraph) fun hac => hac v hv
  refine (TopologicalSort.isAcyclic_iff_no_directedCycle g).1 hg
    ⟨c, (TopologicalSort.directedCycleIn_iff g g.vertices c).2
      ⟨hne, hnd, ?_, ?_, fun x _ => g.vertices_complete x⟩⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    have h := hadj c[i] (by simp)
    rw [List.formPerm_apply_getElem _ hnd] at h
    simp only [Nat.mod_eq_of_lt hi] at h
    exact h
  · obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have h := hadj _ (List.getLast_mem hne)
    rw [List.formPerm_apply_getLast] at h
    exact h

/-- **Functional determination in a belief network.** Let $V$ be a finite type of nodes with
decidable equality, carrying a directed acyclic graph $G$: a directed adjacency graph `g` on $V$
that has no directed cycle (`hg`). The parents of a node $v$ are the nodes $u$ with an edge
$u \to v$ in $G$. Let $F \subseteq V$ be the set of nodes designated as deterministic functions of
their parents. For an observed set $Z \subseteq V$, the set $D_Z$ of nodes determined by $Z$ is
defined recursively along the parent relation, which is well founded because $G$ is acyclic:
$v \in D_Z$ if and only if $v \in Z$, or both $v \in F$ and every parent of $v$ belongs to $D_Z$
(`mem_determined`). This includes every node of $F$ without parents, even for $Z = \varnothing$.
The sets $F$ and $Z$ are arbitrary and may overlap.

Source: R. D. Shachter, *Bayes-Ball: The Rational Pastime (for Determining Irrelevance and
Requisite Information in Belief Networks and Influence Diagrams)*, UAI 1998, §§2.1 and 2.2,
pp. 480–481 (not read; unverified); D. Geiger, T. Verma and J. Pearl, *Identifying Independence
in Bayesian Networks*, Networks 20 (1990), §4, first definition, p. 516 (not read; unverified). -/
def determined [Fintype V] [DecidableEq V] (g : DirectedAdjacency V)
    (hg : TopologicalSort.IsAcyclic g) (F Z : Set V) : Set V :=
  {v | (Digraph.isAcyclic_iff_wellFounded.mp (isAcyclic_toDigraph g hg)).fix
    (C := fun _ => Prop)
    (fun w rec => w ∈ Z ∨ (w ∈ F ∧ ∀ u (hu : u ∈ g.toDigraph.parentsOf w),
      rec u (Digraph.mem_parentsOf.mp hu))) v}

theorem mem_determined [Fintype V] [DecidableEq V] {g : DirectedAdjacency V}
    {hg : TopologicalSort.IsAcyclic g} {F Z : Set V} {v : V} :
    v ∈ determined g hg F Z ↔
      v ∈ Z ∨ (v ∈ F ∧ ∀ u ∈ g.toDigraph.parentsOf v, u ∈ determined g hg F Z) := by
  unfold determined
  rw [Set.mem_ofPred_eq, WellFounded.fix_eq]
  exact Iff.rfl

end Cslib.MachineLearning.GraphicalModels
