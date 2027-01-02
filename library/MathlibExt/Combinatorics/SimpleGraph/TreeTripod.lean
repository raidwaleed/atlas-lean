/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Tripods in finite trees

A finite tree with a vertex `u` of degree at least `3` contains a tripod at `u`: three distinct
leaves, one in the branch of each of three neighbours of `u`, pairwise separated once the edges at
`u` are deleted.

## Main results

* `StatMech.Percolation.ftt_tree_two_leaves`: a finite tree with at least two vertices has two
  distinct leaves. See also `SimpleGraph.IsTree.exists_vert_degree_one_of_nontrivial` (one leaf).
* `StatMech.Percolation.ftt_branch_vertex_of_three_leaves`: a finite tree with three leaves has a
  vertex of degree at least `3`.
* `StatMech.Percolation.ftt_neighbors_separated`: in a forest, distinct neighbours of `u` are not
  connected after deleting the edges at `u`.
* `StatMech.Percolation.ftt_finite_tree_tripod`,
  `StatMech.Percolation.ftt_finite_tree_tripod_with_stems`: the tripod at a branch vertex.
-/

@[expose] public section

open Set SimpleGraph Finset

namespace StatMech.Percolation

/-- A finite tree with at least two vertices has two distinct leaves (degree-`1` vertices). -/
theorem ftt_tree_two_leaves {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∃ a b : V, a ≠ b ∧ T.degree a = 1 ∧ T.degree b = 1 := by
  have := Fintype.one_lt_card_iff_nontrivial.mp hn
  exact hT.exists_ne_and_degree_eq_one

/-- A finite tree with three distinct leaves has a vertex of degree at least `3` (degree count:
`∑ deg = 2 (|V| - 1)`). -/
theorem ftt_branch_vertex_of_three_leaves {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : T.degree a = 1) (hb : T.degree b = 1) (hc : T.degree c = 1) :
    ∃ u : V, 3 ≤ T.degree u := by
  classical
  by_contra! hbranch
  have hbound (v : V) : T.degree v + (if v ∈ ({a, b, c} : Finset V) then 1 else 0) ≤ 2 := by
    split_ifs with hv
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      obtain rfl | rfl | rfl := hv <;> omega
    · exact Nat.le_of_lt_succ (hbranch v)
  have hthree : #({a, b, c} : Finset V) = 3 :=
    Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hbound v
  rw [Finset.sum_add_distrib, T.sum_degrees_eq_twice_card_edges, Finset.sum_ite_mem,
    Finset.univ_inter, ← Finset.card_eq_sum_ones, hthree, Finset.sum_const, Finset.card_univ,
    ← hT.card_edgeFinset, smul_eq_mul] at hsum
  omega

/-- An isolated vertex `u` lies on no walk that starts at a vertex other than `u`. -/
theorem ftt_not_mem_support_of_isolated {V : Type*} {G : SimpleGraph V} {u : V}
    (hiso : ∀ z, ¬ G.Adj u z) : ∀ {a b : V} (w : G.Walk a b), a ≠ u → u ∉ w.support := by
  intro a b w
  induction w with
  | nil => intro ha; simpa using ha.symm
  | @cons a v b hav w ih =>
      intro ha
      have hv : v ≠ u := fun hvu => hiso a (hvu ▸ hav.symm)
      simp only [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨fun h => ha h.symm, ih hv⟩

/-- In an acyclic graph, two distinct neighbours of `u` are not connected once all edges at `u`
are deleted (paths are unique). -/
theorem ftt_neighbors_separated {V : Type*} (G : SimpleGraph V) (hG : G.IsAcyclic)
    {u a b : V} (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) :
    ¬ (G.deleteIncidenceSet u).Reachable a b := by
  intro h
  obtain ⟨w, hw⟩ := h.exists_isPath
  have hu := hG.mem_support_of_ne_mem_support_of_adj_of_isPath
    (hw.mapLe (G.deleteIncidenceSet_le u)) (.of_adj hua.symm) hub.symm (by simp [hab.symm, hub.ne'])
  rw [Walk.support_mapLe_eq_support] at hu
  exact ftt_not_mem_support_of_isolated (fun z hz => (deleteIncidenceSet_adj.mp hz).2.1 rfl)
    w hua.ne' hu

/-- In a finite tree, for each neighbour `v` of `u` there is a leaf reachable from `v` without
using the edges at `u`. -/
theorem ftt_leaf_in_neighbor_branch {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) :
    ∃ l : V, T.degree l = 1 ∧ (T.deleteIncidenceSet u).Reachable v l := by
  -- Take a vertex `l` of the branch at `v` farthest from `u`; its only neighbour is the
  -- penultimate vertex of the path from `u` to `l`.
  obtain ⟨l, hl, hmax⟩ := Set.Finite.exists_maximalFor (T.dist u)
    {x | (T.deleteIncidenceSet u).Reachable v x} (Set.toFinite _) ⟨v, .refl v⟩
  refine ⟨l, ?_, hl⟩
  have hlu : l ≠ u := by
    rintro rfl
    obtain ⟨w⟩ := hl
    exact ftt_not_mem_support_of_isolated (fun z hz => (deleteIncidenceSet_adj.mp hz).2.1 rfl)
      w huv.ne' w.end_mem_support
  obtain ⟨p, hp, hpl⟩ := (hT.connected u l).exists_path_of_dist
  refine degree_eq_one_iff_existsUnique_adj.mpr
    ⟨_, (p.adj_penultimate (Walk.not_nil_of_ne hlu.symm)).symm, fun z hz => ?_⟩
  refine hT.isAcyclic.eq_penultimate_of_adj_end hp hz (by_contra fun hzp => ?_)
  have hzu : z ≠ u := fun h => hzp (h ▸ p.start_mem_support)
  obtain ⟨q, hq, hqz⟩ := (hT.connected u z).exists_path_of_dist
  have hle := hmax (hl.trans (deleteIncidenceSet_adj.mpr ⟨hz, hlu, hzu⟩).reachable)
  have hqp : q = p.concat hz := congrArg Subtype.val <|
    (hT.isAcyclic.subsingleton_path u z).elim ⟨q, hq⟩ ⟨_, hp.concat hzp hz⟩
  rw [hqp, Walk.length_concat] at hqz
  omega

/-- The tripod lemma with stems: three distinct neighbours `stem i` of `u` and three distinct
leaves `leaf i`, each reachable from its stem without the edges at `u`, pairwise disconnected
after deleting the edges at `u`. -/
theorem ftt_finite_tree_tripod_with_stems {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) {u : V}
    (hu : 3 ≤ T.degree u) :
    ∃ stem leaf : Fin 3 → V,
      Function.Injective stem ∧
      (∀ i, T.Adj u (stem i)) ∧
      Function.Injective leaf ∧
      (∀ i, T.degree (leaf i) = 1) ∧
      (∀ i, (T.deleteIncidenceSet u).Reachable (stem i) (leaf i)) ∧
      (∀ i j, i ≠ j →
        ¬ (T.deleteIncidenceSet u).Reachable (leaf i) (leaf j)) := by
  classical
  have hcard : Fintype.card (Fin 3) ≤
      Fintype.card {x // x ∈ T.neighborFinset u} := by
    rw [Fintype.card_fin, Fintype.card_coe,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact hu
  obtain ⟨n⟩ : Nonempty (Fin 3 ↪ {x // x ∈ T.neighborFinset u}) :=
    Function.Embedding.nonempty_iff_card_le.mpr hcard
  let stem : Fin 3 → V := fun i => (n i).1
  have hstemAdj : ∀ i, T.Adj u (stem i) := fun i =>
    (SimpleGraph.mem_neighborFinset T u (stem i)).mp (n i).2
  have hstemInj : Function.Injective stem := fun i j hij =>
    n.injective (Subtype.ext hij)
  choose leaf hleaf hreach using fun i =>
    ftt_leaf_in_neighbor_branch T hT (hstemAdj i)
  have hsep : ∀ i j, i ≠ j →
      ¬ (T.deleteIncidenceSet u).Reachable (leaf i) (leaf j) := by
    intro i j hij hlij
    have hstemNe : stem i ≠ stem j := fun h => hij (hstemInj h)
    have hr : (T.deleteIncidenceSet u).Reachable (stem i) (stem j) :=
      (hreach i).trans (hlij.trans (hreach j).symm)
    exact ftt_neighbors_separated T hT.isAcyclic
      (hstemAdj i) (hstemAdj j) hstemNe hr
  have hleafInj : Function.Injective leaf := by
    intro i j hij
    by_contra hne
    exact hsep i j hne (hij ▸ Reachable.refl (leaf i))
  exact ⟨stem, leaf, hstemInj, hstemAdj, hleafInj, hleaf, hreach, hsep⟩

/-- **Tripod lemma.** A finite tree with a vertex `u` of degree at least `3` has three distinct
leaves that are pairwise disconnected after deleting the edges at `u`. A projection of
`ftt_finite_tree_tripod_with_stems`. -/
theorem ftt_finite_tree_tripod {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) {u : V}
    (hu : 3 ≤ T.degree u) :
    ∃ l : Fin 3 → V,
      Function.Injective l ∧
      (∀ i, T.degree (l i) = 1) ∧
      (∀ i j, i ≠ j →
        ¬ (T.deleteIncidenceSet u).Reachable (l i) (l j)) := by
  obtain ⟨-, leaf, -, -, hleafInj, hleaf, -, hsep⟩ :=
    ftt_finite_tree_tripod_with_stems T hT hu
  exact ⟨leaf, hleafInj, hleaf, hsep⟩

end StatMech.Percolation
