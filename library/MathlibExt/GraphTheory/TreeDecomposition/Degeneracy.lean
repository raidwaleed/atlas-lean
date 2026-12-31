/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Degeneracy
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly

/-!
# Tree-width bounds degeneracy

Root the decomposition tree. For each vertex mark its nearest occurrence to the root.
Among the vertices under consideration, take one whose mark is deepest. Every neighbor
under consideration occurs in that same bag.
-/

open SimpleGraph Finset

open Classical in
/-- **A low-degree vertex from a tree-decomposition.** Let `T` be a finite tree whose bags
`X i` have at most `k + 1` vertices. Suppose they cover every vertex of the finite simple
graph `G`, cover both ends of each edge together, and induce a connected subtree of occurrences
for each vertex. Every nonempty `W` contains a vertex with at most `k` neighbors in `W`.
The vertex type is finite to match the finite-graph convention. The selection argument only
needs finiteness of `W` and the tree. -/
public theorem MathlibExt.treewidth_degeneration_vertex {V B : Type*} [_finiteV : Finite V]
    [Finite B] (G : SimpleGraph V) (k : ℕ) (T : SimpleGraph B) (X : B → Finset V)
    (ht : T.IsTree) (hsize : ∀ i, (X i).card ≤ k + 1) (hcover : ∀ v, ∃ i, v ∈ X i)
    (hedge : ∀ v w, G.Adj v w → ∃ i, v ∈ X i ∧ w ∈ X i)
    (hconn : ∀ v, (T.induce {i | v ∈ X i}).Connected) (W : Finset V) (hW : W.Nonempty) :
    ∃ v ∈ W, (W.filter (fun w ↦ G.Adj v w)).card ≤ k := by
  let _ := Fintype.ofFinite B
  obtain ⟨r⟩ := ht.connected.nonempty
  have nearest (v : V) : ∃ i, v ∈ X i ∧ ∀ j, v ∈ X j → T.dist r i ≤ T.dist r j := by
    obtain ⟨t, ht⟩ := hcover v
    obtain ⟨i, hi, hmin⟩ := (univ.filter fun j ↦ v ∈ X j).exists_min_image (T.dist r)
      ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
    exact ⟨i, (mem_filter.mp hi).2, fun j hj ↦ hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩
  choose top hmem hmin using nearest
  obtain ⟨v, hv, hmax⟩ := W.exists_max_image (fun w ↦ T.dist r (top w)) hW
  refine ⟨v, hv, ?_⟩
  have hsub : W.filter (fun w ↦ G.Adj v w) ⊆ (X (top v)).erase v := by
    intro w hw
    obtain ⟨hw, hadj⟩ := mem_filter.mp hw
    obtain ⟨t, hvt, hwt⟩ := hedge v w hadj
    exact mem_erase.mpr ⟨hadj.ne.symm, ht.deeper_top_mem_of_inter (hconn v) (hconn w)
      (hmem v) (hmem w) (hmin v) (hmin w) ⟨t, hvt, hwt⟩ (hmax w hw)⟩
  refine (card_le_card hsub).trans ?_
  rw [card_erase_of_mem (hmem v)]
  exact Nat.sub_le_iff_le_add.mpr (hsize _)

/-- **Tree-width bounds degeneracy.** If a finite simple graph admits a tree-decomposition
whose bags have size at most `k + 1`, it is `k`-degenerate: every nonempty vertex set contains
a vertex with at most `k` neighbors in that set. -/
public theorem SimpleGraph.HasTreewidthAtMost.isDegenerate {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (h : G.HasTreewidthAtMost k) : G.IsDegenerate k := by
  classical
  obtain ⟨D, hD⟩ := h
  let _ := Fintype.ofFinite V
  let _ : Finite D.ι := D.finite
  let X (i : D.ι) := (D.bag i).toFinset
  have hsize (i : D.ι) : (X i).card ≤ k + 1 := by
    have hi := hD i
    rw [Set.encard_eq_coe_toFinset_card] at hi
    exact_mod_cast hi
  have hcover (v : V) : ∃ i, v ∈ X i := by simpa [X] using D.cover v
  have hedge (v w : V) (hvw : G.Adj v w) : ∃ i, v ∈ X i ∧ w ∈ X i := by
    simpa [X] using D.edge_mem v w hvw
  have hconn (v : V) : (D.T.induce {i | v ∈ X i}).Connected := by
    rw [show {i | v ∈ X i} = {i | v ∈ D.bag i} by ext; simp [X]]
    obtain ⟨i, hi⟩ := D.cover v
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨i, hi⟩, ?_⟩
    rintro ⟨j, hj⟩
    obtain ⟨p, hp⟩ := D.isTree.connected.exists_isPath i j
    exact (p.induce {t | v ∈ D.bag t} fun t ht ↦ D.coherent i j t p hp ht ⟨hi, hj⟩).reachable
  intro W hW _
  obtain ⟨v, hv, hdeg⟩ := MathlibExt.treewidth_degeneration_vertex G k D.T X D.isTree
    hsize hcover hedge hconn W.toFinset (Set.toFinset_nonempty.mpr hW)
  refine ⟨v, Set.mem_toFinset.mp hv, ?_⟩
  have heq : G.neighborSet v ∩ W = (↑(W.toFinset.filter fun w ↦ G.Adj v w) : Set V) := by
    ext w
    simp [and_comm]
  rwa [heq, Set.ncard_coe_finset]
