/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Signed-real cut exchange for Prim

Adapted from CLRS, fourth edition, section 21.2, Prim's algorithm.
Proofs and executable code authored with Codex under Adam Kiezun's authorization.
-/

open scoped BigOperators

namespace SimpleGraph

variable {n : Nat}

/-- Sum of the real weights of the edges of `G`, counting each unordered edge once. -/
@[expose] public noncomputable def totalEdgeWeight (w : Sym2 (Fin n) → ℝ)
    (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, w e

/-- Deleting a present edge and adding an absent non-loop edge replaces its weight. -/
private lemma totalEdgeWeight_deleteEdges_sup_edge (w : Sym2 (Fin n) → ℝ)
    (G : SimpleGraph (Fin n)) {x y u v : Fin n}
    (hxy : G.Adj x y) (huv : u ≠ v) (hnew : ¬G.Adj u v) :
    totalEdgeWeight w (G.deleteEdges {s(x, y)} ⊔ edge u v) =
      totalEdgeWeight w G - w s(x, y) + w s(u, v) := by
  classical
  rw [totalEdgeWeight, totalEdgeWeight]
  refine (Finset.sum_congr (s₂ := insert s(u, v) (G.edgeFinset.erase s(x, y))) ?_
    fun _ _ => rfl).trans ?_
  · ext e
    simp [edgeSet_edge_of_ne huv, or_comm, and_comm]
  · rw [Finset.sum_insert (by simp [hnew]), Finset.sum_erase_eq_sub (by simpa using hxy), add_comm]

/-- A cut respects `A` when no edge of `A` crosses the cut. -/
@[expose] public def RespectsCut (A : SimpleGraph (Fin n)) (S : Set (Fin n)) : Prop :=
  ∀ ⦃u v⦄, A.Adj u v → (u ∈ S ↔ v ∈ S)

private lemma exists_cut_edge_on_path {T A : SimpleGraph (Fin n)} {S : Set (Fin n)}
    {u v : Fin n} (p : T.Walk u v) (hrespect : RespectsCut A S)
    (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x y, T.Adj x y ∧ x ∈ S ∧ y ∉ S ∧ ¬A.Adj x y ∧ s(x, y) ∈ p.edges := by
  obtain ⟨⟨⟨x, y⟩, hxy⟩, hd, hx, hy⟩ := p.exists_boundary_dart S hu hv
  have hnotA : ¬A.Adj x y := by
    intro hA
    exact hy ((hrespect hA).mp hx)
  refine ⟨x, y, hxy, hx, hy, hnotA, ?_⟩
  simpa only [Walk.edges_eq_map_darts, Dart.edge_mk] using
    List.mem_map_of_mem (f := Dart.edge) hd

private lemma not_reachable_delete_edge_of_mem_path {T : SimpleGraph (Fin n)}
    {u v x y : Fin n} (hT : T.IsAcyclic) (p : T.Walk u v) (hp : p.IsPath)
    (he : s(x, y) ∈ p.edges) : ¬(T.deleteEdges {s(x, y)}).Reachable u v := by
  intro hreach
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  have hle := deleteEdges_le (G := T) {s(x, y)}
  have h : q.mapLe hle = p := congrArg Subtype.val
    ((hT.subsingleton_path u v).elim ⟨_, hq.mapLe hle⟩ ⟨p, hp⟩)
  rw [← h, q.edges_mapLe_eq_edges hle] at he
  simpa using q.edges_subset_edgeSet he

private lemma exists_cut_edge_on_tree_path {T A : SimpleGraph (Fin n)} {S : Set (Fin n)}
    {u v : Fin n} (hT : T.IsTree) (hrespect : RespectsCut A S)
    (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x y, T.Adj x y ∧ x ∈ S ∧ y ∉ S ∧ ¬A.Adj x y ∧
      ¬(T.deleteEdges {s(x, y)}).Reachable u v := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u v
  obtain ⟨x, y, hxy, hx, hy, hnotA, he⟩ := exists_cut_edge_on_path p hrespect hu hv
  exact ⟨x, y, hxy, hx, hy, hnotA,
    not_reachable_delete_edge_of_mem_path hT.isAcyclic p hp he⟩

private lemma exchanged_graph_isTree {T : SimpleGraph (Fin n)} {x y u v : Fin n}
    (hT : T.IsTree) (hxy : T.Adj x y) (huv : u ≠ v) (hnew : ¬T.Adj u v)
    (hnreach : ¬(T.deleteEdges {s(x, y)}).Reachable u v) :
    (T.deleteEdges {s(x, y)} ⊔ edge u v).IsTree := by
  rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card] at hT ⊢
  refine ⟨.sup_edge_of_not_reachable hnreach (hT.1.anti (deleteEdges_le _)), ?_⟩
  rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_edge_of_ne huv, Set.union_singleton,
    Set.ncard_exchange (by simpa using hnew) (by simpa using hxy), hT.2]

/-- An edge of `G` from `S` to its complement of least weight among such edges.
Weights can be negative and ties are allowed. -/
@[expose] public def IsLightEdge (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (S : Set (Fin n)) (u v : Fin n) : Prop :=
  u ∈ S ∧ v ∉ S ∧ G.Adj u v ∧
    ∀ ⦃a b⦄, G.Adj a b → a ∈ S → b ∉ S → w s(u, v) ≤ w s(a, b)

private lemma le_deleteEdges_singleton_of_not_adj {A T : SimpleGraph (Fin n)} {x y : Fin n}
    (hAT : A ≤ T) (hnotA : ¬A.Adj x y) : A ≤ T.deleteEdges {s(x, y)} := by
  intro a b hab
  rw [deleteEdges_adj]
  exact ⟨hAT hab, fun h => hnotA (adj_congr_of_sym2 A h |>.mp hab)⟩

/-- **Cut exchange.** Suppose `A` is contained in a spanning tree `T` of `G` and no edge of
`A` crosses the cut defined by `S`. For any light edge from `S` to its complement in `G`,
there is a spanning tree of `G` containing both `A` and that edge, of total weight at most
that of `T`. The weights are arbitrary real numbers. -/
public lemma respectedCut_exchange (G T A : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (S : Set (Fin n)) (u v : Fin n) (hTG : T ≤ G) (hT : T.IsTree) (hAT : A ≤ T)
    (hrespect : RespectsCut A S) (hlight : IsLightEdge G w S u v) :
    ∃ T' : SimpleGraph (Fin n), T' ≤ G ∧ T'.IsTree ∧
      A ⊔ edge u v ≤ T' ∧ totalEdgeWeight w T' ≤ totalEdgeWeight w T := by
  classical
  rcases hlight with ⟨hu, hv, huvG, hminimum⟩
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  by_cases huvT : T.Adj u v
  · exact ⟨T, hTG, hT, sup_le hAT ((edge_le_iff T).mpr (Or.inr huvT)), le_rfl⟩
  obtain ⟨x, y, hxyT, hx, hy, hxyA, hnreach⟩ :=
    exists_cut_edge_on_tree_path hT hrespect hu hv
  let T' := T.deleteEdges {s(x, y)} ⊔ edge u v
  have hT'G : T' ≤ G :=
    sup_le ((deleteEdges_le {s(x, y)}).trans hTG) ((edge_le_iff G).mpr (Or.inr huvG))
  have hcontain : A ⊔ edge u v ≤ T' := sup_le
    ((le_deleteEdges_singleton_of_not_adj hAT hxyA).trans le_sup_left) le_sup_right
  refine ⟨T', hT'G, exchanged_graph_isTree hT hxyT huv huvT hnreach, hcontain, ?_⟩
  change totalEdgeWeight w (T.deleteEdges {s(x, y)} ⊔ edge u v) ≤ totalEdgeWeight w T
  rw [totalEdgeWeight_deleteEdges_sup_edge w T hxyT huv huvT]
  have hweight := hminimum (hTG hxyT) hx hy
  calc
    totalEdgeWeight w T - w s(x, y) + w s(u, v) =
        w s(u, v) + (totalEdgeWeight w T - w s(x, y)) := add_comm _ _
    _ ≤ w s(x, y) + (totalEdgeWeight w T - w s(x, y)) := add_le_add_left hweight _
    _ = totalEdgeWeight w T := by rw [add_comm, sub_add_cancel]

/-- The weight is exactly the canonical edge-finset sum. -/
private lemma totalEdgeWeight_eq_edgeFinset_sum (w : Sym2 (Fin n) → ℝ)
    (G : SimpleGraph (Fin n)) : by
    classical
    exact totalEdgeWeight w G = ∑ e ∈ G.edgeFinset, w e := by
  rfl

end SimpleGraph
