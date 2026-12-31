/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TBRDistanceDefs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.NPComplete.ConjunctiveQueryContainmentSatDecPolyManyOneRedConjunctiveQueryContainment
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Common constructions for reductions to tree distances

`treeEdges` encodes a spine of caterpillars. A `Layout` guarantees that the labels are
used exactly once; it gives the tree checks and a split for every rooted subtree. The
second part turns the padded colouring instance into a graph of vertex-colour choices,
proves the encoding bounds, and composes a reduction from that input with the SAT map.
The two distances use different trees and budgets.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeDistance.Internal

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance

/-! ### Binary trees with named vertices -/

-- Rooted binary trees whose vertices carry numbers.
public inductive NTree
  | leaf (x : ℕ)
  | node (w : ℕ) (l r : NTree)

namespace NTree

-- The number of the root.
private def top : NTree → ℕ
  | leaf x => x
  | node w _ _ => w

-- The numbers of all vertices, children before parents.
@[expose] public def nodes : NTree → List ℕ
  | leaf x => [x]
  | node w l r => l.nodes ++ r.nodes ++ [w]

-- The numbers of the interior vertices.
@[expose] public def inner : NTree → List ℕ
  | leaf _ => []
  | node w l r => l.inner ++ r.inner ++ [w]

-- The edges, each written as child and parent.
private def edges : NTree → List (ℕ × ℕ)
  | leaf _ => []
  | node w l r => (l.top, w) :: (r.top, w) :: (l.edges ++ r.edges)

-- The subtrees.
@[expose] public def subs : NTree → List NTree
  | leaf x => [leaf x]
  | node w l r => node w l r :: (l.subs ++ r.subs)

private theorem top_mem (t : NTree) : t.top ∈ t.nodes := by
  cases t <;> simp [top, nodes]

-- Each tree occurs among its own rooted subtrees.
public theorem self_mem_subs (t : NTree) : t ∈ t.subs := by
  cases t <;> simp [subs]

private theorem edges_fst (t : NTree) : (t.edges.map Prod.fst ++ [t.top]).Perm t.nodes := by
  induction t with
  | leaf x => simp [edges, top, nodes]
  | node w l r hl hr =>
    change (l.top :: r.top :: (l.edges ++ r.edges).map Prod.fst ++ [w]).Perm
      (l.nodes ++ r.nodes ++ [w])
    refine List.Perm.append_right _ ?_
    refine List.Perm.trans ?_ (hl.append hr)
    rw [List.perm_iff_count]
    intro a
    simp only [List.map_append, List.count_cons, List.count_append, List.count_nil]
    omega

private theorem edges_order (t : NTree) : ∀ e ∈ t.edges, [e.1, e.2].Sublist t.nodes := by
  induction t with
  | leaf x => simp [edges]
  | node w l r hl hr =>
    intro e he
    simp only [edges, List.mem_cons, List.mem_append] at he
    have key : ∀ x ∈ l.nodes ++ r.nodes, [x, w].Sublist (l.nodes ++ r.nodes ++ [w]) := fun x hx =>
      (List.singleton_sublist.mpr hx).append (List.Sublist.refl [w])
    rcases he with rfl | rfl | he | he
    · exact key _ (List.mem_append_left _ l.top_mem)
    · exact key _ (List.mem_append_right _ r.top_mem)
    · exact ((hl e he).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    · exact ((hr e he).trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)

private theorem edges_mem (t : NTree) : ∀ e ∈ t.edges, e.1 ∈ t.nodes ∧ e.2 ∈ t.nodes := fun e he =>
  ⟨(t.edges_order e he).subset (by simp), (t.edges_order e he).subset (by simp)⟩

private theorem subs_nodes (t : NTree) : ∀ s ∈ t.subs, s.nodes ⊆ t.nodes := by
  induction t with
  | leaf x => simp [subs]
  | node w l r hl hr =>
    intro s hs
    simp only [subs, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact List.Subset.refl _
    · exact fun x hx => List.mem_append_left _ (List.mem_append_left _ (hl s hs hx))
    · exact fun x hx => List.mem_append_left _ (List.mem_append_right _ (hr s hs hx))

private theorem eq_of_top_mem (t : NTree) (hn : t.nodes.Nodup) :
    ∀ s ∈ t.subs, t.top ∈ s.nodes → s = t := by
  cases t with
  | leaf x => simp [subs]
  | node w l r =>
    intro s hs h
    simp only [subs, List.mem_cons, List.mem_append] at hs
    have hw := (List.nodup_append.mp hn).2.2
    rcases hs with rfl | hs | hs
    · rfl
    · exact absurd rfl (hw w (List.mem_append_left _ (l.subs_nodes s hs h)) w (by simp))
    · exact absurd rfl (hw w (List.mem_append_right _ (r.subs_nodes s hs h)) w (by simp))

private theorem subs_spec_child {w : ℕ} {q o s : NTree} {E : List (ℕ × ℕ)}
    (hE : ∀ e, e ∈ E ↔ e = (q.top, w) ∨ e = (o.top, w) ∨ e ∈ q.edges ∨ e ∈ o.edges)
    (hq : q.nodes.Nodup) (hd : ∀ x ∈ q.nodes, x ∉ o.nodes) (hw : w ∉ q.nodes) (hs : s ∈ q.subs)
    (h1 : ∀ e ∈ q.edges, (e.1 ∈ s.nodes → e.2 ∈ s.nodes ∨ e.1 = s.top) ∧
      (e.2 ∈ s.nodes → e.1 ∈ s.nodes))
    (h2 : s = q ∨ ∃ p, p ∉ s.nodes ∧ (s.top, p) ∈ q.edges) :
    (∀ e ∈ E, (e.1 ∈ s.nodes → e.2 ∈ s.nodes ∨ e.1 = s.top) ∧ (e.2 ∈ s.nodes → e.1 ∈ s.nodes)) ∧
      ∃ p, p ∉ s.nodes ∧ (s.top, p) ∈ E := by
  have hsub := q.subs_nodes s hs
  refine ⟨fun e he => ?_, ?_⟩
  · rcases (hE e).mp he with rfl | rfl | he | he
    · exact ⟨fun h => Or.inr (by rw [q.eq_of_top_mem hq s hs h]), fun h => absurd (hsub h) hw⟩
    · exact ⟨fun h => absurd o.top_mem (hd _ (hsub h)), fun h => absurd (hsub h) hw⟩
    · exact h1 e he
    · obtain ⟨h3, h4⟩ := o.edges_mem e he
      exact ⟨fun h => absurd h3 (hd _ (hsub h)), fun h => absurd h4 (hd _ (hsub h))⟩
  · rcases h2 with rfl | ⟨p, hp, hpe⟩
    · exact ⟨w, hw, (hE _).mpr (Or.inl rfl)⟩
    · exact ⟨p, hp, (hE _).mpr (Or.inr (Or.inr (Or.inl hpe)))⟩

-- A subtree is joined to the rest of the tree by the edge above its root only.
private theorem subs_spec (t : NTree) (hn : t.nodes.Nodup) : ∀ s ∈ t.subs,
    (∀ e ∈ t.edges, (e.1 ∈ s.nodes → e.2 ∈ s.nodes ∨ e.1 = s.top) ∧
      (e.2 ∈ s.nodes → e.1 ∈ s.nodes)) ∧
    (s = t ∨ ∃ p, p ∉ s.nodes ∧ (s.top, p) ∈ t.edges) := by
  induction t with
  | leaf x => simp [subs, edges]
  | node w l r hl hr =>
    obtain ⟨hlr, -, hw⟩ := List.nodup_append.mp hn
    obtain ⟨hnl, hnr, hd⟩ := List.nodup_append.mp hlr
    have hwl : w ∉ l.nodes := fun h => hw w (List.mem_append_left _ h) w (by simp) rfl
    have hwr : w ∉ r.nodes := fun h => hw w (List.mem_append_right _ h) w (by simp) rfl
    intro s hs
    simp only [subs, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact ⟨fun e he => ⟨fun _ => Or.inl (edges_mem _ e he).2, fun _ => (edges_mem _ e he).1⟩,
        Or.inl rfl⟩
    · obtain ⟨h1, h2⟩ := hl hnl s hs
      obtain ⟨h3, h4⟩ := subs_spec_child (w := w) (o := r) (E := (node w l r).edges)
        (fun e => by simp [edges]) hnl (fun x hx hx' => hd x hx x hx' rfl) hwl hs h1 h2
      exact ⟨h3, Or.inr h4⟩
    · obtain ⟨h1, h2⟩ := hr hnr s hs
      obtain ⟨h3, h4⟩ := subs_spec_child (w := w) (o := l) (E := (node w l r).edges)
        (fun e => by simp [edges]; tauto) hnr (fun x hx hx' => hd x hx' x hx rfl) hwr hs h1 h2
      exact ⟨h3, Or.inr h4⟩

end NTree

/-! ### Oriented edge lists -/

private theorem idxOf_lt_of_sublist {L : List ℕ} (hL : L.Nodup) {a b : ℕ} (h : [a, b].Sublist L) :
    L.idxOf a < L.idxOf b := by
  have hp : L.Pairwise fun a b => L.idxOf a < L.idxOf b := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hL.idxOf_getElem i hi, hL.idxOf_getElem j hj]
    exact hij
  simpa using hp.sublist h

-- `E` lists the edges of a tree on `Fin n` with root `m`, each as child and parent, and `L`
-- lists the vertices other than the root, children before parents.
private structure Oriented (n m : ℕ) (E : List (ℕ × ℕ)) (L : List ℕ) : Prop where
  perm : (L ++ [m]).Perm (List.range n)
  fst : (E.map Prod.fst).Perm L
  order : ∀ e ∈ E, [e.1, e.2].Sublist (L ++ [m])

namespace Oriented

variable {n m : ℕ} {E : List (ℕ × ℕ)} {L : List ℕ} (h : Oriented n m E L)

include h

private theorem nodup : (L ++ [m]).Nodup := h.perm.nodup_iff.mpr List.nodup_range

private theorem mem_iff (v : ℕ) : v ∈ L ++ [m] ↔ v < n := by rw [h.perm.mem_iff, List.mem_range]

private theorem lt_of_mem {e : ℕ × ℕ} (he : e ∈ E) : e.1 < n ∧ e.2 < n :=
  ⟨(h.mem_iff _).mp ((h.order e he).subset (by simp)),
    (h.mem_iff _).mp ((h.order e he).subset (by simp))⟩

private theorem idx_lt {e : ℕ × ℕ} (he : e ∈ E) : (L ++ [m]).idxOf e.1 < (L ++ [m]).idxOf e.2 :=
  idxOf_lt_of_sublist h.nodup (h.order e he)

private theorem nodup_fst : (E.map Prod.fst).Nodup :=
  h.fst.nodup_iff.mpr (List.nodup_append.mp h.nodup).1

private theorem simple : E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
  refine ⟨h.nodup_fst.of_map, fun e he => ⟨(h.lt_of_mem he).1, (h.lt_of_mem he).2, fun e' => ?_,
    fun he' => ?_⟩⟩
  · have := h.idx_lt he
    rw [e'] at this
    exact lt_irrefl _ this
  · have h1 := h.idx_lt he
    have h2 := h.idx_lt he'
    dsimp only at h2
    omega

private theorem adj_iff {ls : List ℕ} (u v : Fin n) :
    (graph (n, E, ls)).Adj u v ↔ ((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E := by
  change (SimpleGraph.fromRel fun i j : Fin n => ((i : ℕ), (j : ℕ)) ∈ E).Adj u v ↔ _
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h' => h'.2, fun h' => ⟨?_, h'⟩⟩
  rintro rfl
  rcases h' with h' | h' <;> exact (h.simple.2 _ h').2.2.1 rfl

private theorem degree_eq {ls : List ℕ} (v : Fin n) :
    (graph (n, E, ls)).degree v =
      (E.map Prod.fst).count (v : ℕ) + (E.map Prod.snd).count (v : ℕ) := by
  let P := (E.filter fun e => e.1 = (v : ℕ)).map Prod.snd
  let C := (E.filter fun e => e.2 = (v : ℕ)).map Prod.fst
  have hmP : ∀ u, u ∈ P ↔ ((v : ℕ), u) ∈ E := by
    intro u
    simp only [P, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h1, rfl⟩, rfl⟩
      exact h1
    · exact fun h1 => ⟨_, ⟨h1, rfl⟩, rfl⟩
  have hmC : ∀ u, u ∈ C ↔ (u, (v : ℕ)) ∈ E := by
    intro u
    simp only [C, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h1, rfl⟩, rfl⟩
      exact h1
    · exact fun h1 => ⟨_, ⟨h1, rfl⟩, rfl⟩
  have hnd : (P ++ C).Nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ (h.simple.1.filter _)
      rintro ⟨a, b⟩ h1 ⟨a', b'⟩ h2 (rfl : b = b')
      simp only [List.mem_filter, decide_eq_true_eq] at h1 h2
      rw [h1.2, h2.2]
    · exact h.nodup_fst.sublist (List.filter_sublist.map _)
    · rintro a ha b hb rfl
      exact (h.simple.2 _ ((hmP a).mp ha)).2.2.2 ((hmC a).mp hb)
  have he : ((graph (n, E, ls)).neighborFinset v).map Fin.valEmbedding = (P ++ C).toFinset := by
    ext u
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, List.mem_toFinset, List.mem_append,
      hmP, hmC, h.adj_iff, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨w, h1, rfl⟩
      exact h1
    · intro h1
      have hu : u < n := by
        rcases h1 with h1 | h1
        · exact (h.lt_of_mem h1).2
        · exact (h.lt_of_mem h1).1
      exact ⟨⟨u, hu⟩, h1, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding, he,
    List.toFinset_card_of_nodup hnd, List.length_append]
  simp only [P, C, List.length_map, List.count_eq_countP, List.countP_map,
    ← List.countP_eq_length_filter]
  rfl

private theorem connected {ls : List ℕ} : (graph (n, E, ls)).Connected := by
  have hm : m < n := (h.mem_iff m).mp (by simp)
  have key : ∀ (k : ℕ) (v : Fin n), n - (L ++ [m]).idxOf (v : ℕ) = k →
      (graph (n, E, ls)).Reachable v ⟨m, hm⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hk
      by_cases hv : (v : ℕ) = m
      · rw [show v = ⟨m, hm⟩ from Fin.ext hv]
      · have hvL : (v : ℕ) ∈ L := by
          have := (h.mem_iff v).mpr v.isLt
          simpa [hv] using this
        obtain ⟨e, he, hev⟩ := List.mem_map.mp (h.fst.mem_iff.mpr hvL)
        have hlt := h.idx_lt he
        have hp := (h.lt_of_mem he).2
        have hlen : (L ++ [m]).length = n := by simpa using h.perm.length_eq
        have hidx : (L ++ [m]).idxOf e.2 < n := hlen ▸ List.idxOf_lt_length_of_mem
          ((h.mem_iff _).mpr hp)
        have hadj : (graph (n, E, ls)).Adj v ⟨e.2, hp⟩ :=
          (h.adj_iff _ _).mpr (Or.inl (by rw [← hev]; exact he))
        rw [hev] at hlt
        exact hadj.reachable.trans (ih _ (by dsimp only; omega) ⟨e.2, hp⟩ rfl)
  have : Nonempty (Fin n) := ⟨⟨m, hm⟩⟩
  exact ⟨fun u v => (key _ u rfl).trans (key _ v rfl).symm⟩

private theorem isTree {ls : List ℕ} : (graph (n, E, ls)).IsTree := by
  have hsum : ∀ l : List ℕ, (∀ x ∈ l, x < n) → ∑ v : Fin n, l.count (v : ℕ) = l.length := by
    intro l hl
    rw [Fin.sum_univ_eq_sum_range fun v => l.count v]
    simpa using Multiset.sum_count_eq_card (m := (l : Multiset ℕ)) (s := Finset.range n)
      (fun x hx => Finset.mem_range.mpr (hl x hx))
  have hdeg := (graph (n, E, ls)).sum_degrees_eq_twice_card_edges
  simp only [h.degree_eq, Finset.sum_add_distrib] at hdeg
  rw [hsum _ (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (h.lt_of_mem he).1), hsum _ (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (h.lt_of_mem he).2), List.length_map, List.length_map] at hdeg
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨h.connected, ?_⟩
  have h1 : E.length = L.length := by simpa using h.fst.length_eq
  have h2 : L.length + 1 = n := by simpa using h.perm.length_eq
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← SimpleGraph.edgeFinset_card]
  omega

-- An oriented edge list whose vertices below `m` have no child, whose root `m` has one child and
-- whose other vertices have two describes a phylogenetic tree with leaves `0, …, m`.
-- Appending `m` to both endpoint lists fills in the missing parent and child at the root.
private theorem isPhyloTree (hs : ∀ v < n, (E.map Prod.snd ++ [m]).count v =
    if m ≤ v then 2 else 0) : IsPhyloTree (m + 1) (n, E, List.range (m + 1)) := by
  have hm : m < n := (h.mem_iff m).mp (by simp)
  have hdeg : ∀ v : Fin n, (graph (n, E, List.range (m + 1))).degree v =
      if (v : ℕ) ≤ m then 1 else 3 := by
    intro v
    have hf := ((h.fst.append_right [m]).trans h.perm).count_eq (v : ℕ)
    have hp := hs v v.isLt
    rw [List.count_range, ite_eq_left v.isLt] at hf
    simp only [List.count_append, List.count_singleton, beq_iff_eq] at hf hp
    rw [h.degree_eq]
    split_ifs at hf hp ⊢ <;> omega
  refine ⟨h.simple, h.isTree, by simp, ?_, List.nodup_range, ?_, ?_⟩
  · intro v hv
    have := List.mem_range.mp hv
    dsimp only
    omega
  · intro v
    rw [hdeg]
    simp only [List.mem_range]
    split_ifs with hv
    · simp; omega
    · simp; omega
  · intro v hv
    rw [hdeg] at hv ⊢
    split_ifs at hv ⊢ with h'
    · exact absurd rfl hv
    · rfl

end Oriented

-- A set of vertices joined to the rest of the tree by a single edge gives the split of that
-- edge.
private theorem mem_edgeSplits_of_cut {Y : Type} [Fintype Y] [DecidableEq Y]
    (T : UnrootedBinaryTree Y) {W : Set T.V} {c p : T.V} (hcp : T.G.Adj c p) (hc : c ∈ W)
    (hp : p ∉ W) (h : ∀ a b, T.G.Adj a b → a ∈ W → b ∉ W → a = c ∧ b = p) {A : Finset Y}
    (hA : ∀ x, x ∈ A ↔ (T.label x : T.V) ∈ W) : A ∈ edgeSplits T := by
  have key : ∀ x, x ∈ A ↔ T.G.dist (T.label x) c < T.G.dist (T.label x) p := by
    intro x
    rw [hA]
    constructor
    · intro hx
      by_contra hlt
      obtain ⟨q, hq⟩ := T.isTree.connected.exists_walk_length_eq_dist (T.label x : T.V) p
      obtain ⟨d, hd, h1, h2⟩ := q.exists_boundary_dart W hx hp
      obtain ⟨h3, h4⟩ := h _ _ d.adj h1 h2
      have := dist_add_dist_le_length q (h3 ▸ q.dart_fst_mem_support_of_mem_darts hd)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hcp] at this
      omega
    · intro hlt
      by_contra hx
      obtain ⟨q, hq⟩ := T.isTree.connected.exists_walk_length_eq_dist (T.label x : T.V) c
      obtain ⟨d, hd, h1, h2⟩ := q.exists_boundary_dart Wᶜ hx (fun h' => h' hc)
      obtain ⟨h3, h4⟩ := h _ _ d.adj.symm (not_not.mp h2) h1
      have := dist_add_dist_le_length q (h4 ▸ q.dart_fst_mem_support_of_mem_darts hd)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hcp.symm] at this
      omega
  refine Finset.mem_image.mpr ⟨(p, c), Finset.mem_filter.mpr ⟨by simp, hcp.symm⟩, ?_⟩
  ext x
  rw [key, edgeSide]
  simp

namespace NTree

-- The tree data of a named tree `t` on `n` vertices, with the root `m` joined to the top of `t`.
private theorem oriented {t : NTree} {n m : ℕ} {E : List (ℕ × ℕ)}
    (hn : (t.nodes ++ [m]).Perm (List.range n)) (hE : E.Perm (t.edges ++ [(t.top, m)])) :
    Oriented n m E t.nodes := by
  refine ⟨hn, ?_, ?_⟩
  · refine (hE.map Prod.fst).trans ?_
    simpa using t.edges_fst
  · intro e he
    rcases List.mem_append.mp (hE.mem_iff.mp he) with he | he
    · exact (t.edges_order e he).trans (List.sublist_append_left _ _)
    · obtain rfl := List.mem_singleton.mp he
      exact (List.singleton_sublist.mpr t.top_mem).append (List.Sublist.refl [m])

-- The leaves of a subtree form a side of an edge.
private theorem mem_edgeSplits {t : NTree} {n m : ℕ} {E : List (ℕ × ℕ)}
    (hn : (t.nodes ++ [m]).Perm (List.range n)) (hE : E.Perm (t.edges ++ [(t.top, m)]))
    (h : IsPhyloTree (m + 1) (n, E, List.range (m + 1))) {s : NTree} (hs : s ∈ t.subs)
    {A : Finset (Fin (m + 1))} (hA : ∀ x, x ∈ A ↔ (x : ℕ) ∈ s.nodes) :
    A ∈ edgeSplits (toTree h) := by
  have hO := oriented hn hE
  have hnd := List.nodup_append.mp hO.nodup
  have hm : m ∉ t.nodes := fun h' => hnd.2.2 m h' m (by simp) rfl
  have hsub := t.subs_nodes s hs
  obtain ⟨h1, h2⟩ := t.subs_spec hnd.1 s hs
  have hlt : ∀ x ∈ t.nodes, x < n := fun x hx => (hO.mem_iff x).mp (List.mem_append_left _ hx)
  obtain ⟨p, hp, hpE⟩ : ∃ p, p ∉ s.nodes ∧ (s.top, p) ∈ E := by
    rcases h2 with rfl | ⟨p, hp, hpe⟩
    · exact ⟨m, hm, hE.mem_iff.mpr (by simp)⟩
    · exact ⟨p, hp, hE.mem_iff.mpr (List.mem_append_left _ hpe)⟩
  have h1' : ∀ e ∈ E, (e.1 ∈ s.nodes → e.2 ∈ s.nodes ∨ e.1 = s.top) ∧
      (e.2 ∈ s.nodes → e.1 ∈ s.nodes) := by
    intro e he
    rcases List.mem_append.mp (hE.mem_iff.mp he) with he | he
    · exact h1 e he
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨fun h' => Or.inr (by rw [t.eq_of_top_mem hnd.1 s hs h']),
        fun h' => absurd (hsub h') hm⟩
  -- the parent of the root of `s` is unique
  have uniq : ∀ q, (s.top, q) ∈ E → q = p := by
    intro q hq
    have := List.inj_on_of_nodup_map hO.nodup_fst hq hpE rfl
    exact (Prod.ext_iff.mp this).2
  refine mem_edgeSplits_of_cut (toTree h) (W := {w : Fin n | (w : ℕ) ∈ s.nodes})
    (c := (⟨s.top, hlt _ (hsub s.top_mem)⟩ : Fin n)) (p := (⟨p, (hO.lt_of_mem hpE).2⟩ : Fin n))
    ((hO.adj_iff _ _).mpr (Or.inl hpE)) s.top_mem hp ?_ ?_
  · rintro (a : Fin n) (b : Fin n) hab (ha : (a : ℕ) ∈ s.nodes) (hb : (b : ℕ) ∉ s.nodes)
    rcases (hO.adj_iff a b).mp hab with he | he
    · rcases (h1' _ he).1 ha with h' | h'
      · exact absurd h' hb
      · refine ⟨Fin.ext h', Fin.ext (uniq _ ?_)⟩
        rw [← h']
        exact he
    · exact absurd ((h1' _ he).2 ha) hb
  · intro x
    rw [hA]
    change _ ↔ (List.range (m + 1))[x.val]'(by rw [List.length_range]; exact x.isLt) ∈ s.nodes
    rw [List.getElem_range]

end NTree

/-! ### Caterpillars of caterpillars from lists -/

namespace NTree

-- Hang the leaves `l` one after the other above `t`. The vertex that joins a leaf carries the
-- number `m + x` of the preceding leaf `x`.
@[expose] public def hang (m : ℕ) (t : NTree) (x : ℕ) : List ℕ → NTree
  | [] => t
  | y :: l => hang m (node (m + x) t (leaf y)) y l

-- The caterpillar with leaves `l`.
@[expose] public def block (m : ℕ) : List ℕ → NTree
  | [] => leaf 0
  | x :: l => hang m (leaf x) x l

-- Hang the caterpillars `W` one after the other above `t`. The vertex that joins a caterpillar
-- carries the number `m + x` of its last leaf `x`.
@[expose] public def join (m : ℕ) (t : NTree) : List (List ℕ) → NTree
  | [] => t
  | l :: W => join m (node (m + l.getLastD 0) t (block m l)) W

end NTree

-- The edges at the leaves of a caterpillar `l` and above them.
private def blockEdges (m : ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  (l.take 1).map (fun x => (x, m + x)) ++
    (l.zip l.tail).flatMap fun q => [(q.2, m + q.1), (m + q.1, m + q.2)]

-- The edges of the tree with first leaf `0` and then the caterpillars `W`, with root `m`.
public def treeEdges (m : ℕ) (W : List (List ℕ)) : List (ℕ × ℕ) :=
  W.flatMap (blockEdges m) ++
    (0 :: W.map fun l => m + l.getLastD 0).zip ((W.map fun l => m + l.getLastD 0) ++ [m])

-- For a nonempty block, the backbone adds one parent occurrence for the last leaf's shifted label.
private theorem count_blockEdges (m v : ℕ) {l : List ℕ} (hl : l ≠ []) :
    ((blockEdges m l).map Prod.snd).count v + (if m + l.getLastD 0 = v then 1 else 0) =
      2 * (l.map (m + ·)).count v := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil => rw [two_mul]; simp [blockEdges, List.count_singleton]
    | cons y l =>
      have h := ih (by simp)
      simp only [blockEdges, List.take_succ_cons, List.take_zero, List.tail_cons,
        List.zip_cons_cons, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.count_cons, beq_iff_eq, List.getLastD_cons] at h ⊢
      omega

-- For nonempty blocks, adding the root once gives two parent entries per shifted leaf occurrence.
private theorem count_treeEdges (m v : ℕ) (W : List (List ℕ)) (hne : ∀ l ∈ W, l ≠ []) :
    ((treeEdges m W).map Prod.snd ++ [m]).count v = 2 * ((0 :: W.flatten).map (m + ·)).count v := by
  rw [treeEdges, List.map_append, List.map_snd_zip (by simp)]
  induction W with
  | nil => rw [two_mul]; simp [List.count_cons]
  | cons l W ih =>
    have hb := count_blockEdges m v (hne l (by simp))
    have ht := ih fun a ha => hne a (List.mem_cons_of_mem _ ha)
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.cons_append,
      List.count_append, List.count_cons, beq_iff_eq, List.flatten_cons] at ht ⊢
    omega

namespace NTree

variable {m : ℕ}

private theorem hang_edges (l : List ℕ) : ∀ (t : NTree) (x : ℕ),
    ((hang m t x l).edges ++ [((hang m t x l).top, m + (x :: l).getLastD 0)]).Perm
      (t.edges ++ (t.top, m + x) ::
        ((x :: l).zip l).flatMap fun q => [(q.2, m + q.1), (m + q.1, m + q.2)]) := by
  induction l with
  | nil => intro t x; simp [hang]
  | cons y l ih =>
    intro t x
    refine List.Perm.trans (ih (node (m + x) t (leaf y)) y) ?_
    rw [List.perm_iff_count]
    intro a
    simp only [edges, top, List.zip_cons_cons, List.flatMap_cons, List.count_append,
      List.count_cons, List.count_nil]
    omega

private theorem block_edges {l : List ℕ} (hl : l ≠ []) :
    ((block m l).edges ++ [((block m l).top, m + l.getLastD 0)]).Perm (blockEdges m l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x l => simpa [block, blockEdges, edges, top] using hang_edges (m := m) l (leaf x) x

private theorem join_edges (W : List (List ℕ)) : ∀ (t : NTree), (∀ l ∈ W, l ≠ []) →
    ((join m t W).edges ++ [((join m t W).top, m)]).Perm
      (t.edges ++ (W.flatMap (blockEdges m) ++
        (t.top :: W.map fun l => m + l.getLastD 0).zip
          ((W.map fun l => m + l.getLastD 0) ++ [m]))) := by
  induction W with
  | nil => intro t _; simp [join]
  | cons l W ih =>
    intro t hW
    refine List.Perm.trans (ih (node (m + l.getLastD 0) t (block m l))
      fun l' hl' => hW l' (List.mem_cons_of_mem _ hl')) ?_
    have hb := block_edges (m := m) (hW l (by simp))
    rw [List.perm_iff_count] at hb ⊢
    intro a
    have := hb a
    simp only [edges, top, List.flatMap_cons, List.map_cons, List.cons_append, List.zip_cons_cons,
      List.count_append, List.count_cons, List.count_nil] at this ⊢
    omega

private theorem hang_nodes (l : List ℕ) : ∀ (t : NTree) (x : ℕ),
    ((hang m t x l).nodes ++ [m + (x :: l).getLastD 0]).Perm
      (t.nodes ++ (l ++ (x :: l).map (m + ·))) := by
  induction l with
  | nil => intro t x; simp [hang]
  | cons y l ih =>
    intro t x
    refine List.Perm.trans (ih (node (m + x) t (leaf y)) y) ?_
    rw [List.perm_iff_count]
    intro a
    simp only [nodes, List.map_cons, List.count_append, List.count_cons, List.count_nil]
    omega

-- Adding the last attachment vertex accounts for one internal number per block leaf.
public theorem block_nodes {l : List ℕ} (hl : l ≠ []) :
    ((block m l).nodes ++ [m + l.getLastD 0]).Perm (l ++ l.map (m + ·)) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x l => simpa [block, nodes] using hang_nodes (m := m) l (leaf x) x

private theorem join_nodes (W : List (List ℕ)) : ∀ (t : NTree), (∀ l ∈ W, l ≠ []) →
    (join m t W).nodes.Perm (t.nodes ++ (W.flatten ++ W.flatten.map (m + ·))) := by
  induction W with
  | nil => intro t _; simp [join]
  | cons l W ih =>
    intro t hW
    refine List.Perm.trans (ih (node (m + l.getLastD 0) t (block m l))
      fun l' hl' => hW l' (List.mem_cons_of_mem _ hl')) ?_
    have hb := block_nodes (m := m) (hW l (by simp))
    rw [List.perm_iff_count] at hb ⊢
    intro a
    have := hb a
    simp only [nodes, List.flatten_cons, List.map_append, List.count_append, List.count_cons,
      List.count_nil] at this ⊢
    omega

private theorem hang_inner (l : List ℕ) : ∀ (t : NTree) (x : ℕ),
    ((hang m t x l).inner ++ [m + (x :: l).getLastD 0]).Perm
      (t.inner ++ (x :: l).map (m + ·)) := by
  induction l with
  | nil => intro t x; simp [hang]
  | cons y l ih =>
    intro t x
    refine List.Perm.trans (ih (node (m + x) t (leaf y)) y) ?_
    rw [List.perm_iff_count]
    intro a
    simp only [inner, List.map_cons, List.count_append, List.count_cons, List.count_nil]
    omega

private theorem block_inner {l : List ℕ} (hl : l ≠ []) :
    ((block m l).inner ++ [m + l.getLastD 0]).Perm (l.map (m + ·)) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x l => simpa [block, inner] using hang_inner (m := m) l (leaf x) x

-- Each leaf in a nonempty block contributes one internal vertex, including the attachment.
public theorem join_inner (W : List (List ℕ)) : ∀ (t : NTree), (∀ l ∈ W, l ≠ []) →
    (join m t W).inner.Perm (t.inner ++ W.flatten.map (m + ·)) := by
  induction W with
  | nil => intro t _; simp [join]
  | cons l W ih =>
    intro t hW
    refine List.Perm.trans (ih (node (m + l.getLastD 0) t (block m l))
      fun l' hl' => hW l' (List.mem_cons_of_mem _ hl')) ?_
    have hb := block_inner (m := m) (hW l (by simp))
    rw [List.perm_iff_count] at hb ⊢
    intro a
    have := hb a
    simp only [inner, List.flatten_cons, List.map_append, List.count_append, List.count_cons,
      List.count_nil] at this ⊢
    omega

end NTree

/- A block layout uses 0 as the first spine leaf. The nonempty blocks then list
all the other labels below m exactly once; m is reserved for the extra root leaf. -/
public structure Layout (m : ℕ) (W : List (List ℕ)) : Prop where
  perm : (0 :: W.flatten).Perm (List.range m)
  ne : ∀ l ∈ W, l ≠ []

namespace Layout

variable {m : ℕ} {W : List (List ℕ)} (h : Layout m W)

include h

private theorem nodes_perm :
    (((NTree.leaf 0).join m W).nodes ++ [m]).Perm (List.range (2 * m)) := by
  have h1 := NTree.join_nodes (m := m) W (NTree.leaf 0) h.ne
  have h2 : ((0 :: W.flatten) ++ (0 :: W.flatten).map (m + ·)).Perm (List.range (2 * m)) := by
    rw [two_mul, List.range_add]
    exact h.perm.append (h.perm.map _)
  refine List.Perm.trans ?_ h2
  rw [List.perm_iff_count] at h1 ⊢
  intro a
  have := h1 a
  simp only [NTree.nodes, List.map_cons, List.count_append, List.count_cons, List.count_nil,
    Nat.add_zero] at this ⊢
  omega

private theorem edges_perm : (treeEdges m W).Perm
    (((NTree.leaf 0).join m W).edges ++ [(((NTree.leaf 0).join m W).top, m)]) := by
  have := (NTree.join_edges (m := m) W (NTree.leaf 0) h.ne).symm
  simpa [NTree.edges, NTree.top, treeEdges] using this

-- A layout gives an unrooted binary tree on the labels from 0 through m.
public theorem isPhyloTree : IsPhyloTree (m + 1) (2 * m, treeEdges m W, List.range (m + 1)) := by
  refine (NTree.oriented h.nodes_perm h.edges_perm).isPhyloTree fun v hv => ?_
  rw [count_treeEdges m v W h.ne, (h.perm.map (m + ·)).count_eq, ← List.range'_eq_map_range,
    List.count_range_1', ← two_mul]
  simp [hv]

-- The leaves of a subtree are a side of an edge.
public theorem mem_edgeSplits (hD : IsPhyloTree (m + 1) (2 * m, treeEdges m W, List.range (m + 1)))
    {s : NTree} (hs : s ∈ ((NTree.leaf 0).join m W).subs) {p : ℕ → Prop}
    (hp : ∀ y < m, y ∈ s.nodes ↔ p y) {A : Finset (Fin (m + 1))}
    (hA : ∀ y, y ∈ A ↔ (y : ℕ) < m ∧ p y) : A ∈ edgeSplits (toTree hD) := by
  have hm : m ∉ ((NTree.leaf 0).join m W).nodes := fun h' =>
    (List.nodup_append.mp (h.nodes_perm.nodup_iff.mpr List.nodup_range)).2.2 m h' m (by simp) rfl
  refine NTree.mem_edgeSplits h.nodes_perm h.edges_perm hD hs fun y => (hA y).trans ?_
  by_cases hy : (y : ℕ) < m
  · rw [and_iff_right hy, hp y hy]
  · have : (y : ℕ) = m := by have := y.isLt; omega
    refine iff_of_false (fun h' => hy h'.1) fun h' => hm ?_
    have h'' := NTree.subs_nodes _ s hs h'
    rwa [this] at h''

end Layout

/-! ### From 3-colorings to independent sets -/

-- The graph on the pairs of a vertex below `n` and one of three colors, where `(u, c)` is the
-- number `3 u + c`: two colors of one vertex are joined, and so are equal colors at the ends of
-- an edge of `es`.
@[expose] public def colorEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun u =>
    [(3 * u, 3 * u + 1), (3 * u, 3 * u + 2), (3 * u + 1, 3 * u + 2)]) ++
      es.flatMap fun e =>
        [(3 * e.1, 3 * e.2), (3 * e.1 + 1, 3 * e.2 + 1), (3 * e.1 + 2, 3 * e.2 + 2)]

-- There are three edges per vertex and three per input edge.
public theorem length_colorEdges (n : ℕ) (es : List (ℕ × ℕ)) :
    (colorEdges n es).length = 3 * n + 3 * es.length := by
  simp only [colorEdges, List.length_append, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  omega

-- An edge is within a colour triangle or connects equal colours across an input edge.
public theorem mem_colorEdges {n : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ} : e ∈ colorEdges n es ↔
    (∃ u < n, e = (3 * u, 3 * u + 1) ∨ e = (3 * u, 3 * u + 2) ∨ e = (3 * u + 1, 3 * u + 2)) ∨
      ∃ d ∈ es, e = (3 * d.1, 3 * d.2) ∨ e = (3 * d.1 + 1, 3 * d.2 + 1) ∨
        e = (3 * d.1 + 2, 3 * d.2 + 2) := by
  simp [colorEdges]

-- Bounded, loop-free inputs give bounded, loop-free colour graphs.
public theorem colorEdges_valid {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ e ∈ colorEdges n es, e.1 < 3 * n ∧ e.2 < 3 * n ∧ e.1 ≠ e.2 := by
  intro e he
  rcases mem_colorEdges.mp he with ⟨u, hu, rfl | rfl | rfl⟩ | ⟨d, hd, rfl | rfl | rfl⟩
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  all_goals
    obtain ⟨h1, h2, h3⟩ := h d hd
    dsimp only
    omega

open Cslib.Complexity.Karp (ColProper) in
-- A loopless graph on `n` vertices is 3-colorable exactly when the graph of `colorEdges` has an
-- independent set of `n` vertices.
private theorem independent_iff_coloring {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : (∃ I : Finset ℕ, (∀ u ∈ I, u < 3 * n) ∧ n ≤ I.card ∧
      ∀ e ∈ colorEdges n es, ¬(e.1 ∈ I ∧ e.2 ∈ I)) ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨I, hlt, hcard, hind⟩
    -- the independent set contains at most one color of each vertex, hence exactly one
    have hinj : Set.InjOn (· / 3) (I : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      by_contra hne
      have hx3 := hlt x hx
      have key : ∀ a b, a ∈ I → b ∈ I → a / 3 = b / 3 → a < b → a < 3 * n → False := by
        intro a b ha hb hab hl hn
        have hu : a / 3 < n := by omega
        have := hind (a, b) (mem_colorEdges.mpr (Or.inl ⟨a / 3, hu, by
          simp only [Prod.mk.injEq]; omega⟩))
        exact this ⟨ha, hb⟩
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact key x y hx hy hxy hl hx3
      · exact key y x hy hx hxy.symm hl (hlt y hy)
    have himg : I.image (· / 3) = Finset.range n := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        have := hlt x hx
        rw [Finset.mem_range]
        omega
      · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        exact hcard
    have hex : ∀ u, ∃ c : Fin 3, u < n → 3 * u + c ∈ I := by
      intro u
      by_cases hu : u < n
      · obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_range.mpr hu)
        refine ⟨⟨x % 3, by omega⟩, fun _ => ?_⟩
        rwa [show 3 * u + x % 3 = x by omega]
      · exact ⟨0, fun h' => absurd h' hu⟩
    choose c hc using hex
    refine ⟨c, fun e he heq => ?_⟩
    obtain ⟨h1, h2⟩ := h e he
    have h3 := hc _ h1
    have h4 := hc _ h2
    rw [← heq] at h4
    refine hind (3 * e.1 + c e.1, 3 * e.2 + c e.1)
      (mem_colorEdges.mpr (Or.inr ⟨e, he, ?_⟩)) ⟨h3, h4⟩
    have := (c e.1).isLt
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨c, hc⟩
    have hmem : ∀ x, x ∈ (Finset.range n).image (fun u => 3 * u + (c u : ℕ)) ↔
        ∃ u < n, 3 * u + (c u : ℕ) = x := by
      intro x
      simp
    refine ⟨(Finset.range n).image fun u => 3 * u + (c u : ℕ), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := (hmem x).mp hx
      have := (c u).isLt
      omega
    · rw [Finset.card_image_of_injective, Finset.card_range]
      intro u w huw
      dsimp only at huw
      have := (c u).isLt
      have := (c w).isLt
      omega
    · rintro e he ⟨h1, h2⟩
      obtain ⟨u, hu, h3⟩ := (hmem _).mp h1
      obtain ⟨w, hw, h4⟩ := (hmem _).mp h2
      have := (c u).isLt
      have := (c w).isLt
      rcases mem_colorEdges.mp he with ⟨a, ha, h'⟩ | ⟨d, hd, h'⟩
      · have huw : u = w := by rcases h' with rfl | rfl | rfl <;> dsimp only at h3 h4 <;> omega
        subst huw
        rcases h' with rfl | rfl | rfl <;> dsimp only at h3 h4 <;> omega
      · refine hc d hd (Fin.ext ?_)
        have h5 : u = d.1 := by rcases h' with rfl | rfl | rfl <;> dsimp only at h3 h4 <;> omega
        have h6 : w = d.2 := by rcases h' with rfl | rfl | rfl <;> dsimp only at h3 h4 <;> omega
        rw [← h5, ← h6]
        rcases h' with rfl | rfl | rfl <;> dsimp only at h3 h4 <;> omega

/-! ### Polynomial time -/

section Poly

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natSub const singleton cons append listMap
  listFlatMap listFlatMapIdx ite nil natLt natEq)

variable {α : Type} [BitstringEncoding α]

private theorem polyRaw_last : PolyRaw (fun l : List ℕ => l.getLastD 0) := by
  have hf : ∀ (l : List ℕ) (c : ℕ), l.foldl (fun _ a => a) c = l.getLastD c := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro c
      rw [List.foldl_cons, ih, List.getLastD_cons]
  have h := PolyRaw.foldl (f := fun p : ℕ × ℕ => p.2) snd Polynomial.X (by
    intro c l
    rw [Polynomial.eval_X, hf, PolyRaw.encode_pair, List.length_append, length_delimit]
    cases l with
    | nil => simp; omega
    | cons a l =>
      have : (a :: l).getLastD c ∈ a :: l := by
        rw [List.getLastD_cons, List.getLastD_eq_getLast?]
        exact List.mem_of_getLast? (by simp [List.getLast?_cons])
      have := PolyRaw.length_encode_mem_le this
      omega)
  refine ((pair (const 0) PolyRaw.id).comp h).congr fun l => hf l 0

private theorem polyRaw_blockEdges : PolyRaw (fun p : ℕ × List ℕ => blockEdges p.1 p.2) := by
  have h1 : PolyRaw (fun p : ℕ × List ℕ => p.2.take 1) :=
    ((pair snd (const 0)).comp PolyRaw.dropTakeOne).congr fun p => by simp
  have h2 : PolyRaw (fun p : ℕ × List ℕ => p.2.zip p.2.tail) :=
    (pair snd (snd.comp PolyRaw.tail)).comp PolyRaw.zip
  have h3 : PolyRaw (fun a : (ℕ × List ℕ) × ℕ => a.1.1 + a.2) := natAdd (fst.comp fst) snd
  have h4 : PolyRaw (fun a : (ℕ × List ℕ) × (ℕ × ℕ) => a.1.1 + a.2.1) :=
    natAdd (fst.comp fst) (snd.comp fst)
  have h5 : PolyRaw (fun a : (ℕ × List ℕ) × (ℕ × ℕ) => a.1.1 + a.2.2) :=
    natAdd (fst.comp fst) (snd.comp snd)
  exact append (listMap (f := fun (p : ℕ × List ℕ) x => (x, p.1 + x)) h1 (pair snd h3))
    (listFlatMap (f := fun (p : ℕ × List ℕ) (q : ℕ × ℕ) =>
      [(q.2, p.1 + q.1), (p.1 + q.1, p.1 + q.2)]) h2
      (cons (pair (snd.comp snd) h4) (singleton (pair h4 h5))))

-- The edge list uses only block scans and a zip of consecutive spine vertices.
public theorem polyRaw_treeEdges : PolyRaw (fun p : ℕ × List (List ℕ) => treeEdges p.1 p.2) := by
  have h1 : PolyRaw (fun p : ℕ × List (List ℕ) => p.2.flatMap (blockEdges p.1)) :=
    listFlatMap (f := fun (p : ℕ × List (List ℕ)) l => blockEdges p.1 l) snd
      ((pair (fst.comp fst) snd).comp polyRaw_blockEdges)
  have h2 : PolyRaw (fun p : ℕ × List (List ℕ) => p.2.map fun l => p.1 + l.getLastD 0) :=
    listMap (f := fun (p : ℕ × List (List ℕ)) l => p.1 + l.getLastD 0) snd
      (natAdd (fst.comp fst) (snd.comp polyRaw_last))
  exact append h1 ((pair (cons (const 0) h2) (append h2 (singleton fst))).comp PolyRaw.zip)

variable {E : α → List (ℕ × ℕ)}

private theorem polyRaw_colorEdges {n : α → ℕ} (hnr : PolyRaw fun a => List.range (n a))
    (hE : PolyRaw E) : PolyRaw fun a => colorEdges (n a) (E a) := by
  have h3 : PolyRaw fun p : α × ℕ => 3 * p.2 := natMul (const 3) snd
  have h4 : PolyRaw fun p : α × (ℕ × ℕ) => 3 * p.2.1 := natMul (const 3) (snd.comp fst)
  have h5 : PolyRaw fun p : α × (ℕ × ℕ) => 3 * p.2.2 := natMul (const 3) (snd.comp snd)
  exact append (listFlatMap (f := fun (_ : α) u =>
      [(3 * u, 3 * u + 1), (3 * u, 3 * u + 2), (3 * u + 1, 3 * u + 2)]) hnr
      (cons (pair h3 (natAdd h3 (const 1))) (cons (pair h3 (natAdd h3 (const 2)))
        (singleton (pair (natAdd h3 (const 1)) (natAdd h3 (const 2)))))))
    (listFlatMap (f := fun (_ : α) (e : ℕ × ℕ) =>
      [(3 * e.1, 3 * e.2), (3 * e.1 + 1, 3 * e.2 + 1), (3 * e.1 + 2, 3 * e.2 + 2)]) hE
      (cons (pair h4 h5) (cons (pair (natAdd h4 (const 1)) (natAdd h5 (const 1)))
        (singleton (pair (natAdd h4 (const 2)) (natAdd h5 (const 2)))))))

end Poly

/-! ### The reduction -/

section Reduction

open MetaMathlibExt BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Transducer
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- Both encoders take the original bitstring and the converted colouring instance.
-- Their common graph has a triangle per padded vertex. Both input lengths used for
-- enumeration are bounded by the length of the encoded pair.
public theorem paddedColorData :
    (PolyRaw fun p : List Bool × GraphColoringInstance => 3 * p.1.length) ∧
    (PolyRaw fun p : List Bool × GraphColoringInstance => colorEdges (3 * p.1.length) p.2.2.1) ∧
    (∀ p : List Bool × GraphColoringInstance, p.1.length ≤ (bitEncode p).length) ∧
    (∀ p : List Bool × GraphColoringInstance, p.2.2.1.length ≤ (bitEncode p).length) := by
  have hn : PolyRaw fun p : List Bool × GraphColoringInstance => 3 * p.1.length :=
    PolyRaw.natMul (PolyRaw.const 3) (PolyRaw.fst.comp PolyRaw.length)
  have hes : PolyRaw fun p : List Bool × GraphColoringInstance => p.2.2.1 :=
    (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have h1 : ∀ p : List Bool × GraphColoringInstance, p.1.length ≤ (bitEncode p).length := by
    intro p
    have := PolyRaw.length_le_encode_list p.1
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have h2 : ∀ p : List Bool × GraphColoringInstance, p.2.2.1.length ≤ (bitEncode p).length := by
    intro p
    have := PolyRaw.length_le_encode_list p.2.2.1
    rw [PolyRaw.encode_prod, PolyRaw.encode_prod p.2, PolyRaw.encode_prod p.2.2,
      List.length_append, List.length_append, List.length_append, length_delimit, length_delimit,
      length_delimit]
    omega
  have hnr := PolyRaw.range hn (Polynomial.C 3 * Polynomial.X) (fun p => by
    have := h1 p
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  exact ⟨hn, polyRaw_colorEdges hnr hes, h1, h2⟩

private theorem length_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    n + es.length ≤ (encodeE n es).length := by
  have h : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
  omega

-- The padding covers every endpoint. The required independent set has one choice
-- for each padded vertex, including the isolated vertices introduced by padding.
public theorem paddedColor_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∀ e ∈ gad n es, e.1 < 3 * (encodeE n es).length ∧
      e.2 < 3 * (encodeE n es).length ∧ e.1 ≠ e.2) ∧
    (col3Dec (encodeE n es) = true ↔ ∃ I : Finset ℕ,
      (∀ u ∈ I, u < 3 * (3 * (encodeE n es).length)) ∧ 3 * (encodeE n es).length ≤ I.card ∧
      ∀ e ∈ colorEdges (3 * (encodeE n es).length) (gad n es), ¬ (e.1 ∈ I ∧ e.2 ∈ I)) := by
  have hlen := length_encodeE n es
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hb' : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have hb'' : ∀ e ∈ gad n es, e.1 < 3 * (encodeE n es).length ∧
      e.2 < 3 * (encodeE n es).length ∧ e.1 ≠ e.2 := fun e he => by
    obtain ⟨h1, h2, h3⟩ := hb' e he
    exact ⟨by omega, by omega, h3⟩
  refine ⟨hb'', ?_⟩
  rw [← graphColoringDec_target hb]
  simp only [MetaMathlibExt.Complexity.NPComplete.GraphColoring.graphColoringDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right hw]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hb', ← independent_iff_coloring
    (fun e he => ⟨(hb'' e he).1, (hb'' e he).2.1⟩)]

-- Apply the general reduction from colouring to a polynomial encoder that also reads the
-- converted instance, supplied by the encoding transducer.
public theorem viaColor {α : Type} [BitstringEncoding α]
    {D : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    {f : List Bool × GraphColoringInstance → α} (hf : PolyRaw f)
    (hc : ∀ {n : ℕ} {es : List (ℕ × ℕ)}, (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      col3Dec (encodeE n es) = D (bitEncode (f (encodeE n es, target n es)))) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec D := by
  open Cslib.Complexity.PolynomialEncoding.FrameLoop in
  obtain ⟨F, hF, henc⟩ := hf
  refine ConjunctiveQueryContainment.satDec_polyManyOneRed_of_coloring
    ((polyPack polyEncode isPolyTime_convF).comp hF) fun n es hb => ?_
  rw [Function.comp_apply, convF_encodeE, ← PolyRaw.encode_pair, henc]
  exact hc hb

end Reduction

end MetaMathlibExt.Complexity.NPComplete.TreeDistance.Internal
