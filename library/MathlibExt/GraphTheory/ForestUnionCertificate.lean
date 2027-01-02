/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.Blob
public import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat

/-!
# Sparse certificates from successive maximal spanning forests

We use labelled edges throughout. A forest is recognized by its bridges: in the restriction
to its edge set, every selected edge is itself a cut. Since cuts are closed under symmetric
difference, every subset of a finite forest is a cut of that forest. This gives the size bound
without forgetting parallel edges. A loop is never a bridge.
-/

public section

namespace Graph

open Set
open scoped symmDiff

variable {V E : Type*} {G : Graph V E}

private abbrev forest (G : Graph V E) (A : Set E) := ∀ e ∈ A, (G.restrict A).IsBridge e
private abbrev prefixEdges (F : ℕ → Set E) (k : ℕ) := ⋃ j < k, F j
private abbrev greedy (G : Graph V E) (F : ℕ → Set E) :=
  ∀ i, Maximal (fun A : Set E ↦ A ⊆ G.edgeSet \ prefixEdges F i ∧ forest G A) (F i)

private theorem restrict_cut (G : Graph V E) (A : Set E) (S : Set V) :
    (G.restrict A).edgeCut S = A ∩ G.edgeCut S := by
  rw [Graph.restrict_le.edgeCut_eq_inter, Graph.edgeSet_restrict]
  ext e; exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨G.edgeCut_subset_edgeSet h.2, h.1⟩, h.2⟩⟩

private theorem prefix_succ (F : ℕ → Set E) (k : ℕ) :
    prefixEdges F (k + 1) = prefixEdges F k ∪ F k := Set.biUnion_lt_succ F k

/-- For a label `e` not in `S` (`hn`), the symmetric difference of `{e}` and `S` is `insert e S`. -/
private theorem singleton_symmDiff {e : E} {S : Set E} (hn : e ∉ S) : {e} ∆ S = insert e S :=
  (Set.disjoint_singleton_left.mpr hn).symmDiff_eq_sup.trans Set.singleton_union

/-- **Cut characterization and size of a labelled forest.** In a finite undirected multigraph
with $n\ge1$ vertices, an edge set $A$ is a forest exactly when every subset of $A$ is a cut
of the spanning restriction to $A$. Equivalently, it suffices to check the singleton cuts,
i.e. that all edges of $A$ are bridges there. Such a forest has at most $n-1$ edges.

Source: G. Bezdrighin et al., *Deterministic Distributed Sparse and Ultra-Sparse Spanners and
Connectivity Certificates*, [Appendix G, p. 29](https://arxiv.org/pdf/2204.14086v2#page=29),
for the forest size estimate in the certificate argument. The subset-cut characterization is
proved here for edge-labelled multigraphs. -/
theorem forest_cut_subsets_and_size (G : Graph V E) [Finite G.vertexSet] [Finite G.edgeSet]
    (A : Set E) (vertices : G.vertexSet.Nonempty) :
    ((∀ e ∈ A, (G.restrict A).IsBridge e) ↔ ∀ B ⊆ A, (G.restrict A).IsEdgeCut B) ∧
      ((∀ e ∈ A, (G.restrict A).IsBridge e) → A.ncard ≤ G.vertexSet.ncard - 1) := by
  classical
  let H := G.restrict A
  have all (h : forest G A) (B : Set E) : B ⊆ A → H.IsEdgeCut B := by
    intro sub
    have fin := (Set.toFinite G.edgeSet).subset (fun e he ↦ ((h e (sub he)).mem_edgeSet).1)
    induction B, fin using Set.Finite.induction_on with
    | empty =>
      have zero : H.edgeCut ∅ = ∅ := by ext e; simp [Graph.mem_edgeCut_iff]
      exact zero ▸ H.isEdgeCut_edgeCut ∅
    | @insert e S hn _ ih =>
      have prev := ih (fun x hx ↦ sub (Set.mem_insert_of_mem _ hx))
      have one := (h e (sub (Set.mem_insert ..))).isEdgeCut_singleton
      exact singleton_symmDiff hn ▸ one.symmDiff prev
  refine ⟨⟨all, fun h e he ↦ h {e} (Set.singleton_subset_iff.mpr he)⟩, ?_⟩
  intro hf
  obtain ⟨r, hr⟩ := vertices
  have sub : 𝒫 A ⊆ H.edgeCut '' 𝒫 (G.vertexSet \ {r}) := by
    intro B hB
    obtain ⟨S, hs, eq⟩ := (all hf B hB).exists_edgeCut
    by_cases mem : r ∈ S
    · exact ⟨H.vertexSet \ S, Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.mpr mem),
        H.edgeCut_vertexSet_diff.trans eq⟩
    · exact ⟨S, Set.subset_sdiff_singleton hs mem, eq⟩
  have hA := (Set.toFinite G.edgeSet).subset (fun e he ↦ ((hf e he).mem_edgeSet).1)
  have hV : (G.vertexSet \ {r}).Finite := (Set.toFinite G.vertexSet).sdiff
  have bound := (Set.ncard_le_ncard sub (hV.powerset.image _)).trans
    (Set.ncard_image_le hV.powerset)
  rw [Set.ncard_powerset _ hA, Set.ncard_powerset _ hV] at bound
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
  have split := Set.ncard_sdiff_singleton_add_one hr
  omega

/-- If every edge of `A` is a bridge of the restriction to `A` (`h`), and the edge `e` crosses the
shore `S` (`cross`) while no edge of `A` does (`miss`), then every edge of `insert e A` is a bridge
of the restriction to `insert e A`. -/
private theorem insert_alone {A : Set E} {e : E} {S : Set V} (h : forest G A)
    (cross : e ∈ G.edgeCut S) (miss : Disjoint A (G.edgeCut S)) : forest G (insert e A) := by
  have one : (G.restrict (insert e A)).IsBridge e := isBridge_iff_exists_edgeCut_eq.mpr
    ⟨S, by rw [restrict_cut, Set.insert_inter_of_mem cross, miss.inter_eq, insert_empty_eq]⟩
  rintro a (rfl | ha)
  · exact one
  obtain ⟨T, ht⟩ := isBridge_iff_exists_edgeCut_eq.mp (h a ha)
  rw [restrict_cut] at ht
  have cut := (G.restrict (insert e A)).isEdgeCut_edgeCut T
  rw [restrict_cut] at cut
  by_cases m : e ∈ G.edgeCut T
  · have ne : e ∉ ({a} : Set E) := fun eq ↦ Set.disjoint_left.mp miss (eq ▸ ha) cross
    rw [Set.insert_inter_of_mem m, ht, ← singleton_symmDiff ne] at cut
    exact one.isEdgeCut_singleton.right_of_symmDiff cut
  · rwa [Set.insert_inter_of_notMem m, ht] at cut

private theorem layer_hits {A D : Set E} (h : Maximal (fun A ↦ A ⊆ D ∧ forest G A) A)
    {S : Set V} {e : E} (he : e ∈ D) (hc : e ∈ G.edgeCut S) : (A ∩ G.edgeCut S).Nonempty := by
  by_contra! miss
  have dis : Disjoint A (G.edgeCut S) := Set.disjoint_iff_inter_eq_empty.mpr miss
  have up := h.le_of_ge ⟨Set.insert_subset he h.prop.1, insert_alone h.prop.2 hc dis⟩
    (Set.subset_insert ..)
  exact Set.disjoint_left.mp dis (up (Set.mem_insert ..)) hc

private theorem captured {F : ℕ → Set E} [Finite G.edgeSet] (hF : greedy G F) (S : Set V) (k : ℕ) :
    G.edgeCut S ⊆ prefixEdges F k ∨ k ≤ (prefixEdges F k ∩ G.edgeCut S).ncard := by
  induction k with
  | zero => exact .inr (Nat.zero_le _)
  | succ k ih =>
    rw [prefix_succ]
    by_cases all : G.edgeCut S ⊆ prefixEdges F k
    · exact .inl (all.trans Set.subset_union_left)
    · apply Or.inr
      obtain ⟨e, cross, out⟩ := Set.not_subset.mp all
      obtain ⟨a, ha, ca⟩ := layer_hits (hF k) ⟨G.edgeCut_subset_edgeSet cross, out⟩ cross
      have fresh := ((hF k).prop.1 ha).2
      have bound := ih.resolve_left all
      have grow : prefixEdges F k ∩ G.edgeCut S ⊂ (prefixEdges F k ∪ F k) ∩ G.edgeCut S :=
        Set.ssubset_iff_of_subset (Set.inter_subset_inter_left _ Set.subset_union_left) |>.mpr
          ⟨a, ⟨Or.inr ha, ca⟩, fun m ↦ fresh m.1⟩
      have lt := Set.ncard_lt_ncard grow (Set.toFinite G.edgeSet |>.subset
        (Set.inter_subset_right.trans G.edgeCut_subset_edgeSet)); omega

/-- **Successive maximal forests preserve every cut up to the threshold.** In a finite
undirected multigraph on $n\ge1$ vertices, take a maximal spanning forest of the remaining
edges at each step. For every $k\ge0$ their first $k$ layers form a spanning subgraph with at
most $k(n-1)$ edges. Each cut keeps all its original edge labels or keeps at least $k$ of
them. In particular every cut of size at most $k$ is unchanged. For any family of shores,
the minimum cut sizes agree after capping at $k$; taking nontrivial shores gives the global
bound and taking shores separating two vertices gives the local bound. A forest is specified
by the requirement that every selected edge is a bridge of its spanning restriction.

Sources:
- G. Bezdrighin et al., *Deterministic Distributed Sparse and Ultra-Sparse Spanners and
  Connectivity Certificates*, [Appendix G, p. 29](https://arxiv.org/pdf/2204.14086v2#page=29),
  for the per-cut guarantee and the forest edge bound. Here loops and parallel edges are allowed,
  as is $k=0$; the minimum over an empty family of shores is taken to be zero.
- K. Kawarabayashi and M. Thorup, *Deterministic Edge Connectivity in Near-Linear Time*,
  [§6.2, p. 38](https://arxiv.org/pdf/1411.5123v5#page=38), for the maximal-forest construction
  attributed to Nagamochi and Ibaraki in the simple-graph setting. -/
theorem forest_union_cut_certificate (G : Graph V E) [Finite G.vertexSet] [Finite G.edgeSet]
    (vertices : G.vertexSet.Nonempty) (F : ℕ → Set E)
    (layers : ∀ i, Maximal (fun A : Set E ↦ A ⊆ G.edgeSet \ (⋃ j < i, F j) ∧
      ∀ e ∈ A, (G.restrict A).IsBridge e) (F i)) (k : ℕ) :
    let A := ⋃ j < k, F j
    let H := G.restrict A
    A.ncard ≤ k * (G.vertexSet.ncard - 1) ∧
      (∀ S : Set V, H.edgeCut S = G.edgeCut S ∨ k ≤ (H.edgeCut S).ncard) ∧
      (∀ S : Set V, (G.edgeCut S).ncard ≤ k → H.edgeCut S = G.edgeCut S) ∧
      ∀ D : Set (Set V), min (sInf ((fun S ↦ (H.edgeCut S).ncard) '' D)) k =
        min (sInf ((fun S ↦ (G.edgeCut S).ncard) '' D)) k := by
  intro A H
  have size (j : ℕ) : (prefixEdges F j).ncard ≤ j * (G.vertexSet.ncard - 1) := by
    induction j with
    | zero => simp [prefixEdges]
    | succ j ih =>
      rw [prefix_succ, Nat.succ_mul]
      exact (Set.ncard_union_le ..).trans (Nat.add_le_add ih
        ((forest_cut_subsets_and_size G (F j) vertices).2 (layers j).prop.2))
  have fin (S : Set V) := (Set.toFinite G.edgeSet).subset (G.edgeCut_subset_edgeSet (S := S))
  have cuts (S : Set V) : H.edgeCut S = G.edgeCut S ∨ k ≤ (H.edgeCut S).ncard := by
    rw [restrict_cut]; rcases captured (G := G) layers S k with all | le
    · exact Or.inl (Set.inter_eq_right.mpr all)
    · exact Or.inr le
  have sub (S : Set V) : H.edgeCut S ⊆ G.edgeCut S :=
    (restrict_cut G A S).trans_subset Set.inter_subset_right
  refine ⟨size k, cuts, fun S hs ↦ (cuts S).elim id fun le ↦
    Set.eq_of_subset_of_ncard_le (sub S) (hs.trans le) (fin S), fun D ↦ ?_⟩
  obtain rfl | hn := D.eq_empty_or_nonempty
  · simp
  have mono : Monotone (min · k) := fun _ _ le ↦ min_le_min_right k le
  have capped (S : Set V) : min (H.edgeCut S).ncard k = min (G.edgeCut S).ncard k := by
    rcases cuts S with eq | le
    · rw [eq]
    · rw [min_eq_right le, min_eq_right (le.trans (Set.ncard_le_ncard (sub S) (fin S)))]
  rw [mono.map_csInf (hn.image _), mono.map_csInf (hn.image _)]
  simp only [Set.image_image, capped]

/-- If no edge of `K` crosses `S` (`empty`) and a chain of adjacencies of `K` (`reach`) joins a
point `x` of `S` (`hx`) to `y`, then `y` lies in `S`. -/
private theorem closed_on_walk (K : Graph V E) {S : Set V} (empty : K.edgeCut S = ∅)
    {x y : V} (reach : Relation.ReflTransGen K.Adj x y) (hx : x ∈ S) : y ∈ S := by
  induction reach with
  | refl => exact hx
  | tail _ step ih =>
    obtain ⟨e, link⟩ := step
    by_contra out
    exact Set.eq_empty_iff_forall_notMem.mp empty e (mem_edgeCut_iff.mpr ⟨_, _, link, ih, out⟩)

private theorem cut_after_deletion (P : Graph V E) (S : Set V) (D : Set E) :
    (P.deleteEdges D).edgeCut S = P.edgeCut S \ D := by
  rw [← restrict_edgeSet_sdiff_eq_deleteEdges, restrict_cut, Set.sdiff_inter_right_comm,
    Set.inter_eq_right.mpr P.edgeCut_subset_edgeSet]

/-- **Cut certificates and edge failures are equivalent.** For a spanning restriction of an
undirected multigraph with finitely many edges, keeping all or at least $k$ labels on
every cut is equivalent to preserving all connected components after any common deletion of
fewer than $k$ labels. This includes $k=0$, where both requirements are vacuous.

Source: G. Bezdrighin et al., *Deterministic Distributed Sparse and Ultra-Sparse Spanners and
Connectivity Certificates*, [Appendix G, p. 29](https://arxiv.org/pdf/2204.14086v2#page=29),
for the all-or-at-least-$k$ criterion. The equivalence with simultaneous failures is stated
here for spanning restrictions of edge-labelled multigraphs. -/
theorem cut_certificate_iff_preserves_failures (G : Graph V E) [Finite G.edgeSet]
    (A : Set E) (k : ℕ) :
    (∀ S : Set V, (G.restrict A).edgeCut S = G.edgeCut S ∨
      k ≤ ((G.restrict A).edgeCut S).ncard) ↔
    ∀ D : Set E, D.encard < k → ∀ x y : G.vertexSet,
      (((G.restrict A).deleteEdges D).toSimpleGraph.Reachable x y ↔
        (G.deleteEdges D).toSimpleGraph.Reachable x y) := by
  let H := G.restrict A
  constructor
  · intro cert D small x y
    refine ⟨fun r ↦ r.mono ?_, fun r ↦ ?_⟩
    · exact fun _ _ h ↦ ⟨h.1, h.2.mono (deleteEdges_mono_left restrict_le D)⟩
    let S := {v | Relation.ReflTransGen (H.deleteEdges D).Adj x v}
    have closed : (H.deleteEdges D).edgeCut S = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
      obtain ⟨u, v, link, hu, hv⟩ := mem_edgeCut_iff.mp he
      exact hv (hu.tail ⟨e, link⟩)
    rw [cut_after_deletion, Set.sdiff_eq_empty] at closed
    have eq : H.edgeCut S = G.edgeCut S := (cert S).resolve_right fun le ↦ small.not_ge
      ((Nat.cast_le.mpr le).trans ((Set.ncard_le_encard _).trans (Set.encard_le_encard closed)))
    exact toSimpleGraph_reachable_iff.mpr (closed_on_walk (G.deleteEdges D)
      ((cut_after_deletion G S D).trans (Set.sdiff_eq_empty.mpr (eq ▸ closed)))
      (toSimpleGraph_reachable_iff.mp r) .refl)
  intro preserve S
  let D := H.edgeCut S
  by_cases big : k ≤ D.ncard
  · exact .inr big
  apply Or.inl
  apply Set.Subset.antisymm
  · rw [restrict_cut]; exact Set.inter_subset_right
  intro e he; by_contra miss
  obtain ⟨u, v, link, hu, hv⟩ := Graph.mem_edgeCut_iff.mp he
  let x : G.vertexSet := ⟨u, link.left_mem⟩
  let y : G.vertexSet := ⟨v, link.right_mem⟩
  have path : (G.deleteEdges D).toSimpleGraph.Reachable x y :=
    SimpleGraph.Adj.reachable
      ⟨fun eq ↦ hv ((show u = v from congrArg Subtype.val eq) ▸ hu), e, link, miss⟩
  have no : (H.deleteEdges D).edgeCut S = ∅ := by rw [cut_after_deletion, Set.sdiff_self]
  have fin : D.Finite := (Set.toFinite G.edgeSet).subset
    (fun e he ↦ (H.edgeCut_subset_edgeSet he).1)
  have small : D.encard < k := by rw [← fin.cast_ncard_eq]; exact_mod_cast lt_of_not_ge big
  exact hv (closed_on_walk _ no
    (toSimpleGraph_reachable_iff.mp ((preserve D small x y).mpr path)) hu)

/-- **Nested sparse certificates exist simultaneously for every threshold.** In a finite
undirected multigraph with $n\ge1$ vertices, there is a single sequence of successive maximal
forests whose first $k$ layers, for every $k$, have at most $k(n-1)$ edges and preserve all
connected components after any common deletion of fewer than $k$ edge labels. The layers
may be empty when the only residual edges are loops.

Source: G. Bezdrighin et al., *Deterministic Distributed Sparse and Ultra-Sparse Spanners and
Connectivity Certificates*, [Appendix G, p. 29](https://arxiv.org/pdf/2204.14086v2#page=29),
for successive forest extraction and the size and cut guarantees; no algorithmic running
time is asserted here. -/
theorem exists_nested_forest_certificates (G : Graph V E) [Finite G.vertexSet] [Finite G.edgeSet]
    (vertices : G.vertexSet.Nonempty) :
    ∃ F : ℕ → Set E, (∀ i, Maximal (fun A : Set E ↦ A ⊆ G.edgeSet \ (⋃ j < i, F j) ∧
      ∀ e ∈ A, (G.restrict A).IsBridge e) (F i)) ∧
      ∀ k, let A := ⋃ j < k, F j
           A.ncard ≤ k * (G.vertexSet.ncard - 1) ∧
           ∀ D : Set E, D.encard < k → ∀ x y : G.vertexSet,
             (((G.restrict A).deleteEdges D).toSimpleGraph.Reachable x y ↔
               (G.deleteEdges D).toSimpleGraph.Reachable x y) := by
  classical
  have step (P : Set E) : ∃ A, Maximal (fun B : Set E ↦ B ⊆ G.edgeSet \ P ∧ forest G B) A := by
    let choices := {B : Set E | B ⊆ G.edgeSet \ P ∧ forest G B}
    have fin : choices.Finite := (Set.toFinite G.edgeSet).powerset.subset
      (fun B hB ↦ hB.1.trans Set.sdiff_subset)
    refine fin.exists_maximal ⟨∅, Set.empty_subset _, ?_⟩
    exact fun e he ↦ he.elim
  choose layer maximal using step
  let P (i : ℕ) := Nat.rec (motive := fun _ ↦ Set E) ∅ (fun _ A ↦ A ∪ layer A) i
  let F (i : ℕ) := layer (P i)
  have eq (i : ℕ) : prefixEdges F i = P i := by
    induction i with
    | zero => simp [prefixEdges, P]
    | succ i ih => rw [prefix_succ, ih]
  have hf : greedy G F := by
    intro i; rw [eq]; exact maximal (P i)
  refine ⟨F, hf, ?_⟩
  intro k
  have cert := forest_union_cut_certificate G vertices F hf k
  exact ⟨cert.1, (cut_certificate_iff_preserves_failures ..).mp cert.2.1⟩

end Graph
