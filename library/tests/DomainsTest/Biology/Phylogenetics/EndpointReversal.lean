/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.EndpointReversal

/-!
# Incident targets for both kinds of endpoint move

The two leaves are `5, 6`. The second split `i` and the reticulation `j` can use any
two of `2, 3, 4` in that order. The third name is free for a subdivision.
-/

namespace DomainsTest.Biology.Phylogenetics.EndpointReversal

open Domains.Biology.Phylogenetics.EndpointReversal WantedExt.Biology.OrchardNetworksWanted

private def edges (i j : Fin 7) : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (1, i), (1, j), (i, j), (i, 5), (j, 6)}

private def net (i j : Fin 7) : NetworkData (Fin 7) (Fin 7) where
  vertices := {0, 1, i, j, 5, 6}
  graph := ⟨fun a b => (a, b) ∈ edges i j⟩
  root := 0
  taxa := {5, 6}
  label v := if v ∈ ({5, 6} : Finset (Fin 7)) then some v else none

private theorem indeg (i j v : Fin 7) : indegree (net i j) v =
    (Finset.univ.filter fun u => (u, v) ∈ edges i j).card := by
  unfold indegree Digraph.parentsOf net
  rw [Finset.filter_congr_decidable]

private theorem outdeg (i j v : Fin 7) : outdegree (net i j) v =
    (Finset.univ.filter fun u => (v, u) ∈ edges i j).card := by
  unfold outdegree net
  rw [Finset.filter_congr_decidable]

private theorem valid (i j : Fin 7) (h : 2 ≤ i ∧ i < j ∧ j ≤ 4) :
    InTier {5, 6} 1 (net i j) := by
  have asc : ∀ a b, (a, b) ∈ edges i j → a < b := by decide +revert
  have ha : (net i j).graph.IsAcyclic :=
    Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 7).symm)
      fun a b hab => asc a b hab
  refine ⟨⟨⟨ha, ?_⟩, ?_⟩, rfl, ?_⟩
  all_goals clear ha asc
  · simp only [IsTreeNode, IsReticulation, IsLeaf, indeg, outdeg, ExistsUnique]
    simp only [net]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +revert
  · simp only [IsTreeNode, IsReticulation, indeg, outdeg]
    simp only [net]
    decide +revert
  · refine Finset.card_eq_one.mpr ⟨j, ?_⟩
    ext v
    simp only [Finset.mem_filter, IsReticulation, indeg, outdeg, Finset.mem_singleton]
    simp only [net]
    decide +revert

-- Move the head of 1 → 3 onto 2 → 3, then the tail of 2 → 5 onto 1 → 2.
private theorem incident_edits :
    Relocates (net 2 3) .head (net 2 4) ∧ Relocates (net 2 4) .tail (net 3 4) := by
  refine ⟨⟨1, 3, 4, subdivide (deleteArc (net 2 3) 1 3) 2 3 4,
    show (1, 3) ∈ edges 2 3 by decide, ?head, ⟨by decide, 2, 3, ?target₁, rfl⟩,
    ⟨?fresh₁, 4, 6, by decide, by decide, ?_, ?_, ?_, ?splice₁⟩,
    show (1, 4) ∈ edges 2 4 by decide⟩,
    ⟨5, 2, 3, subdivide (deleteArc (net 2 4) 2 5) 1 2 3,
      show (2, 5) ∈ edges 2 4 by decide, ?tail, ⟨by decide, 1, 2, ?target₂, rfl⟩,
      ⟨?fresh₂, 3, 4, by decide, by decide, ?_, ?_, ?_, ?splice₂⟩,
      show (3, 5) ∈ edges 3 4 by decide⟩⟩
  case head =>
    simp only [Kind.Eligible, IsReticulation, indeg, outdeg]
    simp only [net]
    decide
  case tail =>
    simp only [Kind.Eligible, IsTreeNode, indeg, outdeg]
    simp only [net]
    decide
  case target₁ | target₂ =>
    simp only [Kind.cut, deleteArc, net]
    decide
  case fresh₁ | fresh₂ => simp [subdivide, deleteArc, net]
  case splice₁ | splice₂ =>
    simp only [Kind.cut, suppress, subdivide, deleteArc, net, NetworkData.mk.injEq, and_true]
    constructor
    · ext v
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      decide +revert
    · ext a b
      decide +revert
  all_goals
    simp only [subdivide, deleteArc, net]
    decide

private def point (i j : Fin 7) (h : 2 ≤ i ∧ i < j ∧ j ≤ 4) : Tier ({5, 6} : Finset (Fin 7)) 1 :=
  Quot.mk Isomorphic ⟨7, net i j, valid i j h⟩

/-- Traversing these two incident-target edits backwards keeps each move's kind. -/
example : (moves {5, 6} 1).MTr (point 3 4 (by decide)) [.tail, .head] (point 2 3 (by decide)) := by
  have hh : (moves {5, 6} 1).Tr (point 2 3 (by decide)) .head (point 2 4 (by decide)) :=
    ⟨7, _, _, valid 2 3 (by decide), valid 2 4 (by decide), rfl, rfl, incident_edits.1⟩
  have ht : (moves {5, 6} 1).Tr (point 2 4 (by decide)) .tail (point 3 4 (by decide)) :=
    ⟨7, _, _, valid 2 4 (by decide), valid 3 4 (by decide), rfl, rfl, incident_edits.2⟩
  exact (reverse_moves (.stepL hh (.stepL ht .refl))).1

end DomainsTest.Biology.Phylogenetics.EndpointReversal
