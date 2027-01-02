/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.FlagPersistence
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Relative neighbors and component-joining edges of a Rips filtration

In a finite cloud, compare each edge with the graph of strictly shorter edges. Keep the edge
if its endpoints are in different components of that graph. When the pair distances are
distinct and the cloud is nonempty, the resulting graph is a spanning tree. It is contained in
the relative neighborhood graph, which excludes edges admitting a two-edge detour with both
edges strictly shorter. Removing the tree from the latter graph leaves at most
`n ^ 2 / 4 - (n - 1)` unordered edges. No simplex ordering at a tied distance is assumed.

## References

* G. T. Toussaint, *The relative neighbourhood graph of a finite planar set*, Pattern
  Recognition 12 (1980), 261–268, §2, pp. 262–263 and Theorem 1, p. 264.
  https://www-cgrl.cs.mcgill.ca/~godfried/teaching/mir-reading-assignments/RNG.pdf
* J. Erickson, *Algorithms*, Chapter 7, subsection “Kruskal’s Algorithm”,
  https://jeffe.cs.illinois.edu/teaching/algorithms/book/07-mst.pdf, PDF pp. 9–10.
* J. Aslam et al., *TAaCGH Suite for Detecting Cancer—Specific Copy Number Changes Using
  Topological Signatures*, Entropy 24 (2022), 896,
  §3, proofs of Propositions 3–4, p. 9.
-/

open SimpleGraph Finset Set Function

namespace MathlibExt.Topology.TDA

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ} (p : Fin n → X)

private abbrev d (a b : Fin n) := dist (p a) (p b)

/-- **Relative neighborhood graph of a finite cloud.** Two distinct labels of points $a,b$ are
adjacent when no point of the cloud is strictly closer to each endpoint than the endpoints are
to one another. Distances equal to $d(a,b)$ do not exclude the edge.

Source: G. T. Toussaint, *The relative neighbourhood graph of a finite planar set*,
[PDF](https://www-cgrl.cs.mcgill.ca/~godfried/teaching/mir-reading-assignments/RNG.pdf#page=2),
Pattern Recognition 12 (1980), §2, pp. 262–263, for distinct planar points. Here points are
labelled and distances may come from any pseudometric. -/
@[expose] public def relativeNeighborhoodGraph : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ¬ ∃ c,
     dist (p a) (p c) < dist (p a) (p b) ∧ dist (p b) (p c) < dist (p a) (p b)
  symm := ⟨fun a b h ↦ ⟨h.1.symm, by
    rw [show dist (p b) (p a) = dist (p a) (p b) from _root_.dist_comm ..]
    exact fun ⟨c, hc, hc'⟩ ↦ h.2 ⟨c, hc', hc⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Component-joining graph of the strict Rips filtration.** The vertices are the labels of
the cloud. Two labels $a,b$ are adjacent when there is no path from $a$ to $b$ consisting only
of edges of length strictly less than $d(a,b)$.

Source: J. Erickson, *Algorithms*,
[Chapter 7](https://jeffe.cs.illinois.edu/teaching/algorithms/book/07-mst.pdf#page=10), subsection
“Kruskal’s Algorithm”, PDF pp. 9–10, for the component test when scanning edges in increasing
weight order. Here the test refers to the entire strictly shorter Rips graph, even with ties. -/
@[expose] public def ripsJoiningGraph : SimpleGraph (Fin n) where
  Adj a b := ¬ (strictRipsGraph p (dist (p a) (p b))).Reachable a b
  symm := ⟨fun a b h ↦ by
    rw [show dist (p b) (p a) = dist (p a) (p b) from _root_.dist_comm ..]
    exact fun h' ↦ h h'.symm⟩
  loopless := ⟨fun _ h ↦ h .rfl⟩

/-- **A Rips edge joining two components is a relative neighborhood edge.** An edge whose
endpoints are disconnected in the strictly shorter graph has no point of the cloud strictly
closer to both endpoints than the length of that edge. No distinct-distance condition is needed.

Source: G. T. Toussaint, *The relative neighbourhood graph of a finite planar set*,
[PDF](https://www-cgrl.cs.mcgill.ca/~godfried/teaching/mir-reading-assignments/RNG.pdf#page=4),
Pattern Recognition 12 (1980), Theorem 1, p. 264, for the planar minimum spanning tree
inclusion. The assertion here uses the strictly shorter component test in a finite pseudometric
cloud rather than choosing a minimum spanning tree. -/
public theorem ripsJoiningGraph_le_relativeNeighborhoodGraph :
    ripsJoiningGraph p ≤ relativeNeighborhoodGraph p := by
  intro a b h
  refine ⟨Adj.ne h, ?_⟩
  rintro ⟨c, hac, hbc⟩
  have ha : a ≠ c := by
    intro eqn
    subst c
    exact (lt_irrefl _) ((_root_.dist_comm (p a) (p b)).trans_lt hbc)
  have hb : c ≠ b := by rintro rfl; exact (lt_irrefl _) hac
  let G := strictRipsGraph p (d p a b)
  exact h ((show G.Adj a c from ⟨ha, hac⟩).reachable.trans
    (show G.Adj c b from ⟨hb, (_root_.dist_comm ..).trans_lt hbc⟩).reachable)

private lemma joining_preconnected : (ripsJoiningGraph p).Preconnected := by
  let R (u v : Fin n × Fin n) := d p u.1 u.2 < d p v.1 v.2
  have : IsTrans _ R := ⟨fun _ _ _ ↦ lt_trans⟩
  have : Std.Irrefl R := ⟨fun _ ↦ lt_irrefl _⟩
  let T := ripsJoiningGraph p
  suffices h : ∀ z : Fin n × Fin n, T.Reachable z.1 z.2 from fun a b ↦ h (a, b)
  intro z
  apply (Finite.wellFounded_of_trans_of_irrefl R).induction z
  rintro ⟨a, b⟩ ih
  by_cases h : (strictRipsGraph p (d p a b)).Reachable a b
  · obtain ⟨w⟩ := h
    have lift {i j} (walk : (strictRipsGraph p (d p a b)).Walk i j) : T.Reachable i j := by
      induction walk with
      | nil => exact .rfl
      | @cons i j _ he _ h' => exact (ih (i, j) he.2).trans h'
    exact lift w
  · exact (show T.Adj a b from h).reachable

private def edgeLength : Sym2 (Fin n) → ℝ := Sym2.lift ⟨d p, fun _ _ ↦ _root_.dist_comm ..⟩

private lemma distinct_pairs
    (hd : Set.InjOn (fun e : Fin n × Fin n ↦ d p e.1 e.2) {e | e.1 < e.2})
    {a b c v : Fin n} (hab : a ≠ b) (hcv : c ≠ v) (he : d p a b = d p c v) :
    s(a, b) = s(c, v) := by
  wlog h : a < b generalizing a b
  · exact Sym2.eq_swap.trans (this hab.symm ((_root_.dist_comm ..).trans he)
      (hab.lt_or_gt.resolve_left h))
  wlog h' : c < v generalizing c v
  · exact (this hcv.symm (he.trans (_root_.dist_comm ..))
      (hcv.lt_or_gt.resolve_left h')).trans Sym2.eq_swap
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hd (x₁ := (a, b)) (x₂ := (c, v)) h h' he)
  rfl

private lemma joining_acyclic
    (hd : Set.InjOn (fun e : Fin n × Fin n ↦ d p e.1 e.2) {e | e.1 < e.2}) :
    (ripsJoiningGraph p).IsAcyclic := by
  classical
  let T := ripsJoiningGraph p
  -- A cycle cannot close at its longest edge: the other edges are all strictly shorter.
  have ac (s : Finset (Sym2 (Fin n))) : (s : Set _) ⊆ T.edgeSet →
      (fromEdgeSet (s : Set (Sym2 (Fin n)))).IsAcyclic := by
    induction s using Finset.induction_on_max_value (edgeLength p) with
    | empty => simp
    | insert e s he hmax ih =>
      induction e using Sym2.ind with | _ a b =>
        rw [Finset.coe_insert, Set.insert_subset_iff, Set.insert_eq, fromEdgeSet_union, sup_comm]
        rintro ⟨(hab : T.Adj a b), hs⟩
        refine (ih hs).sup_edge_of_not_reachable (u := a) (v := b) fun h ↦ hab (h.mono ?_)
        intro i j hij
        obtain ⟨hm, hne⟩ := (fromEdgeSet_adj _).mp hij
        exact ⟨hne, (hmax s(i, j) hm).lt_of_ne fun hlen ↦
          he (distinct_pairs p hd hne hab.ne hlen ▸ hm)⟩
  have h := ac T.edgeFinset (by simp)
  simpa [T] using h

/-- **Component-joining Rips edges form a spanning tree when distances are distinct.** For a
nonempty cloud of $n$ labelled points with distinct distances on unordered pairs, keep exactly
those edges whose endpoints have no path of strictly shorter edges. The graph on the original
$n$ labels with these edges is connected and acyclic.

Source: J. Erickson, *Algorithms*,
[Chapter 7](https://jeffe.cs.illinois.edu/teaching/algorithms/book/07-mst.pdf#page=10), subsection
“Kruskal’s Algorithm”, PDF pp. 9–10, for the increasing-weight spanning-tree construction.
Here the graph is specified by strict Rips reachability; no weight optimality is asserted. -/
public theorem ripsJoiningGraph_isTree (hn : 0 < n)
    (hd : Set.InjOn (fun e : Fin n × Fin n ↦ dist (p e.1) (p e.2)) {e | e.1 < e.2}) :
    (ripsJoiningGraph p).IsTree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨⟨joining_preconnected p⟩, joining_acyclic p hd⟩

-- With distinct distances, a relative neighborhood edge cannot be a triangle's longest side.
private lemma longer_side
    (hd : Set.InjOn (fun e : Fin n × Fin n ↦ d p e.1 e.2) {e | e.1 < e.2})
    {a b c : Fin n} (ab : (relativeNeighborhoodGraph p).Adj a b) (hac : a ≠ c) (hbc : b ≠ c) :
    d p a b < d p a c ∨ d p a b < d p b c := by
  by_contra! h
  have ne {i : Fin n} (hic : i ≠ c) : d p i c ≠ d p a b := fun e ↦ by
    simpa [Sym2.eq_iff, hac.symm, hbc.symm] using distinct_pairs p hd hic ab.ne e
  exact ab.2 ⟨c, h.1.lt_of_ne (ne hac), h.2.lt_of_ne (ne hbc)⟩

/-- **Distinct pair distances rule out triangles in the relative neighborhood graph.** If the
unordered pairs of labels have distinct distances, no three labels of the finite cloud are
pairwise adjacent in its relative neighborhood graph.

Source: G. T. Toussaint, *The relative neighbourhood graph of a finite planar set*,
[PDF](https://www-cgrl.cs.mcgill.ca/~godfried/teaching/mir-reading-assignments/RNG.pdf#page=2),
Pattern Recognition 12 (1980), §2, pp. 262–263, for the planar relative neighborhood criterion.
The triangle-free assertion here concerns that criterion with distinct distances in any
finite labelled pseudometric cloud. -/
public theorem relativeNeighborhoodGraph_cliqueFree_three
    (hd : Set.InjOn (fun e : Fin n × Fin n ↦ dist (p e.1) (p e.2)) {e | e.1 < e.2}) :
    (relativeNeighborhoodGraph p).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, ab, ac, bc, -⟩ := is3Clique_iff.mp hs
  have h₁ := longer_side p hd ab ac.ne bc.ne
  have h₂ := longer_side p hd ac ab.ne bc.ne'
  have h₃ := longer_side p hd bc ab.ne' ac.ne'
  simp only [d, _root_.dist_comm (p c) (p b), _root_.dist_comm (p b) (p a),
    _root_.dist_comm (p c) (p a)] at h₁ h₂ h₃
  grind

/-- **Edge count after removing the component-joining tree from the relative neighborhood graph.**
For a cloud of $n\ge1$ labelled points with distinct distances on unordered pairs, let $R$ be
its relative neighborhood graph and $T$ its graph of edges joining components of the strictly
shorter graph. The number of edges in $R\setminus T$ plus $n-1$ equals the number of edges in
$R$, and this sum is at most $\lfloor n^2/4\rfloor$.

Source: G. T. Toussaint, *The relative neighbourhood graph of a finite planar set*,
[PDF](https://www-cgrl.cs.mcgill.ca/~godfried/teaching/mir-reading-assignments/RNG.pdf#page=4),
Pattern Recognition 12 (1980), Theorem 1, p. 264, for the inclusion of the planar minimum
spanning tree. The triangle-free edge count is proved here using Mathlib's Mantel bound.
The statement counts graph edges, not homology classes. J. Aslam et al., *TAaCGH Suite*,
*Entropy* 24 (2022), 896, §3, proofs of Propositions 3–4, p. 9. -/
public theorem ripsRemainingEdges_count (hn : 0 < n)
    (hd : Set.InjOn (fun e : Fin n × Fin n ↦ dist (p e.1) (p e.2)) {e | e.1 < e.2}) :
    let R := relativeNeighborhoodGraph p
    let T := ripsJoiningGraph p
    (R \ T).edgeSet.ncard + (n - 1) = R.edgeSet.ncard ∧ R.edgeSet.ncard ≤ n ^ 2 / 4 := by
  classical
  let R := relativeNeighborhoodGraph p
  let T := ripsJoiningGraph p
  have ht := (ripsJoiningGraph_isTree p hn hd).ncard_edgeSet_add_one
  rw [Nat.card_fin] at ht
  change T.edgeSet.ncard + 1 = n at ht
  have hr := Set.ncard_sdiff_add_ncard_of_subset
    (SimpleGraph.edgeSet_mono (ripsJoiningGraph_le_relativeNeighborhoodGraph p))
  rw [← SimpleGraph.edgeSet_sdiff, show T.edgeSet.ncard = n - 1 by omega] at hr
  have hm := (relativeNeighborhoodGraph_cliqueFree_three p hd).card_edgeFinset_le (r := 2)
  rw [turanNumber_two, Fintype.card_fin, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
    at hm
  exact ⟨hr, hm⟩

end MathlibExt.Topology.TDA
