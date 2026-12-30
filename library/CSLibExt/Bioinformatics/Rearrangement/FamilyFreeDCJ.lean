/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BipartiteMatching
public import CSLibExt.Bioinformatics.Rearrangement.DCJDistance
public import CSLibExt.Bioinformatics.Rearrangement.SingleCut
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The family-free DCJ similarity

Genomes on the genes `Fin n` are main's `Cslib.Bioinformatics.Rearrangement.SingleCut.Genome`, as
in `CSLibExt.Bioinformatics.Rearrangement.DCJDistance`: gene `g` has the extremities `2g` (tail)
and `2g + 1` (head), and a genome is a simple graph on the extremities `Fin (2n)` in which each
extremity lies in at most one adjacency.

* `NormalizedSimilarity`: a similarity of the genes of two genomes with values in `[0, 1]`.
* `geneSimilarityGraph`: the gene similarity graph of a normalized similarity.
* `IsMatching`, `IsMaximalMatching`: matchings and maximal matchings of the gene similarity graph.
* `matchedPair`, `deleteGenes`, `reducedGenomeA`, `reducedGenomeB`: the reduced genomes that a
  matching induces, with its matched pairs as common genes and the unmatched genes deleted.
* `extremityWeight`, `componentSize`, `componentWeight`: the edge weights, the number of edges
  and the weight of a component of the weighted adjacency graph of the reduced genomes.
* `ffdcjSimilarityOf`: the family-free DCJ similarity of a matching.
* `ffdcjSimilarity`: the family-free DCJ similarity of two genomes, its maximum over maximal
  matchings. Maximal matchings exist (`exists_isMaximalMatching`), and a lower bound on the
  maximum is a maximal matching that attains it (`le_ffdcjSimilarity_iff`).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.FamilyFreeDCJ

open MetaMathlibExt.Complexity.NPComplete.DCJMedian
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
open Cslib.Bioinformatics.Rearrangement.SingleCut (Genome)

/-- **Normalized similarity.** For genes $\mathcal A = \{0, \ldots, n_A - 1\}$ of a genome $A$
and $\mathcal B = \{0, \ldots, n_B - 1\}$ of a genome $B$, a normalized similarity is a function
$\sigma : \mathcal A \times \mathcal B \to [0, 1]$.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
structure NormalizedSimilarity (nA nB : ℕ) where
  /-- The similarity $\sigma(a, b)$ of gene $a$ of $A$ and gene $b$ of $B$. -/
  sim : Fin nA → Fin nB → ℝ
  /-- Similarities are nonnegative. -/
  nonneg : ∀ a b, 0 ≤ sim a b
  /-- Similarities are at most one. -/
  le_one : ∀ a b, sim a b ≤ 1

variable {nA nB : ℕ}

/-- **Gene similarity graph.** For a normalized similarity $\sigma$ of the genes $\mathcal A$ and
$\mathcal B$, the gene similarity graph $GS_\sigma(A, B)$ is the bipartite graph on
$\mathcal A \cup \mathcal B$ (here `Fin nA ⊕ Fin nB`) with an edge $\{a, b\}$, of weight
$\sigma(a, b)$, whenever $\sigma(a, b) > 0$. The degree of a gene is its number of edges in it
(`SimpleGraph.degree`).

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def geneSimilarityGraph (σ : NormalizedSimilarity nA nB) : SimpleGraph (Fin nA ⊕ Fin nB) where
  Adj u v := match u, v with
    | .inl a, .inr b => 0 < σ.sim a b
    | .inr b, .inl a => 0 < σ.sim a b
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

@[simp]
theorem geneSimilarityGraph_adj_inl_inr (σ : NormalizedSimilarity nA nB) (a : Fin nA)
    (b : Fin nB) : (geneSimilarityGraph σ).Adj (.inl a) (.inr b) ↔ 0 < σ.sim a b := by
  rfl

open Classical in
/-- **Matching of the gene similarity graph.** A matching of $GS_\sigma(A, B)$ is a finite set
$M$ of its edges, here pairs $(a, b)$ with $\sigma(a, b) > 0$, no two of which share a gene: main's
`Cslib.Algorithms.Lean.BipartiteMatching.IsMatching` for the adjacency lists of $GS_\sigma(A, B)$,
which list for each gene $a$ of $A$ the genes $b$ of $B$ with $\sigma(a, b) > 0$.

It is stated for a set of pairs rather than as Mathlib's `SimpleGraph.Subgraph.IsMatching` of a
subgraph, because the reduced genomes number the matched pairs as their common genes
(`matchedPair`).

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def IsMatching (σ : NormalizedSimilarity nA nB) (M : Finset (Fin nA × Fin nB)) : Prop :=
  Cslib.Algorithms.Lean.BipartiteMatching.IsMatching
    (fun a => (List.finRange nB).filter fun b => decide (0 < σ.sim a b)) M

open Classical in
-- A pair of a matching is an edge of the gene similarity graph.
theorem IsMatching.adj {σ : NormalizedSimilarity nA nB} {M : Finset (Fin nA × Fin nB)}
    (hM : IsMatching σ M) {p : Fin nA × Fin nB} (hp : p ∈ M) :
    (geneSimilarityGraph σ).Adj (.inl p.1) (.inr p.2) := by
  have h := hM.edge p hp
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h
  exact h

/-- **Maximal matching.** A matching $M$ of $GS_\sigma(A, B)$ is maximal when no matching of
$GS_\sigma(A, B)$ strictly contains it (Mathlib's `Maximal` for `IsMatching`). The set of maximal
matchings is $\mathbb M$.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def IsMaximalMatching (σ : NormalizedSimilarity nA nB) (M : Finset (Fin nA × Fin nB)) : Prop :=
  Maximal (IsMatching σ) M

/-- **Matched pair of a common gene.** The matched pairs of a matching $M$ of $GS_\sigma(A, B)$
are numbered $e_0, \ldots, e_{|M| - 1}$ (by `Finset.equivFin`), and the matched pair
$e_i = (a, b)$ becomes the common gene $i$ of the reduced genomes.

The definition does not use the hypothesis that $M$ is a matching, which is the page's setting.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def matchedPair (σ : NormalizedSimilarity nA nB) (M : Finset (Fin nA × Fin nB))
    (_hM : IsMatching σ M) (j : Fin M.card) : Fin nA × Fin nB :=
  (M.equivFin.symm j).1

-- The matched pair of a common gene is a pair of the matching.
theorem matchedPair_mem (σ : NormalizedSimilarity nA nB) (M : Finset (Fin nA × Fin nB))
    (hM : IsMatching σ M) (j : Fin M.card) : matchedPair σ M hM j ∈ M :=
  (M.equivFin.symm j).2

-- Distinct common genes come from distinct matched pairs.
theorem matchedPair_injective (σ : NormalizedSimilarity nA nB) (M : Finset (Fin nA × Fin nB))
    (hM : IsMatching σ M) : Function.Injective (matchedPair σ M hM) :=
  fun _ _ h => M.equivFin.symm.injective (Subtype.ext h)

/-- **Deleting genes.** For a genome $G$ on the genes $0, \ldots, n - 1$ and genes
$g(0), \ldots, g(m - 1)$ of $G$, the genome on the genes $0, \ldots, m - 1$ obtained by deleting
the other genes of $G$ and renaming gene $g(j)$ to $j$. A deleted gene is removed from its
chromosome, so that the two extremities on either side of a run of deleted genes become adjacent:
two distinct extremities $x$ and $y$ of the result are adjacent when the extremities of the same
kind (tail or head) of the genes $g(\lfloor x/2 \rfloor)$ and $g(\lfloor y/2 \rfloor)$ are joined
in $G$ through deleted genes only, that is, connected in the union of $G$ with the edges joining
the tail and the head of each deleted gene.

The definition does not use the hypotheses that $G$ is a genome and that the kept genes
$g(0), \ldots, g(m - 1)$ are distinct, which are the page's setting.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
def deleteGenes {n m : ℕ} (G : SimpleGraph (Fin (2 * n))) (_hG : IsGenome G) (g : Fin m → Fin n)
    (_hg : Function.Injective g) : SimpleGraph (Fin (2 * m)) where
  Adj x y := x ≠ y ∧
    (G ⊔ SimpleGraph.fromRel fun u v : Fin (2 * n) =>
        u.val / 2 = v.val / 2 ∧ ∀ j, (g j).val ≠ u.val / 2).Reachable
      ⟨2 * (g ⟨x.val / 2, by omega⟩).val + x.val % 2, by have := (g ⟨x.val / 2, by omega⟩).2; omega⟩
      ⟨2 * (g ⟨y.val / 2, by omega⟩).val + y.val % 2, by have := (g ⟨y.val / 2, by omega⟩).2; omega⟩
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

-- A connected graph in which every degree is at most two has at most two vertices of degree at
-- most one: three of them would leave too few edges for it to be connected.
private theorem card_le_two_of_connected {V : Type} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hH : H.Connected) (hdeg : ∀ v, H.degree v ≤ 2) (S : Finset V)
    (hS : ∀ v ∈ S, H.degree v ≤ 1) : S.card ≤ 2 := by
  classical
  by_contra h3
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hle : ∑ v, (H.degree v + if v ∈ S then 1 else 0) ≤ ∑ _v : V, 2 := by
    refine Finset.sum_le_sum fun v _ => ?_
    split_ifs with hv
    · have := hS v hv; omega
    · have := hdeg v; omega
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, hsum, Finset.filter_mem_eq_inter, Finset.univ_inter] at hle
  have hconn := hH.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hconn
  push_cast at hle
  omega

-- Deleting genes from a genome gives a genome: an extremity that keeps its gene reaches at most
-- one other such extremity through deleted genes, as the component of `G` and the tail-to-head
-- edges of the deleted genes that contains it has every degree at most two.
theorem isGenome_deleteGenes {n m : ℕ} {G : SimpleGraph (Fin (2 * n))} (hG : IsGenome G)
    {g : Fin m → Fin n} (hg : Function.Injective g) : IsGenome (deleteGenes G hG g hg) := by
  classical
  intro v x y hx hy
  by_contra hxy
  set D : SimpleGraph (Fin (2 * n)) := SimpleGraph.fromRel fun u v : Fin (2 * n) =>
    u.val / 2 = v.val / 2 ∧ ∀ j, (g j).val ≠ u.val / 2 with hD
  set E := G ⊔ D with hE
  let lift : Fin (2 * m) → Fin (2 * n) := fun x =>
    ⟨2 * (g ⟨x.val / 2, by omega⟩).val + x.val % 2,
      by have := (g ⟨x.val / 2, by omega⟩).2; omega⟩
  have hlift_val (z : Fin (2 * m)) : (lift z).val / 2 = (g ⟨z.val / 2, by omega⟩).val := by
    simp only [lift]; omega
  have hlift_inj : Function.Injective lift := by
    intro z w h
    have hv := congrArg Fin.val h
    simp only [lift] at hv
    have hg' : (g ⟨z.val / 2, by omega⟩).val = (g ⟨w.val / 2, by omega⟩).val := by omega
    have := Fin.ext_iff.1 (hg (Fin.ext hg'))
    simp only at this
    exact Fin.ext (by omega)
  -- `D` has at most one edge at each vertex
  have hDuniq (u p q : Fin (2 * n)) (hp : D.Adj u p) (hq : D.Adj u q) : p = q := by
    simp only [hD, SimpleGraph.fromRel_adj] at hp hq
    have h1 : p.val / 2 = u.val / 2 := by rcases hp.2 with h | h <;> omega
    have h2 : q.val / 2 = u.val / 2 := by rcases hq.2 with h | h <;> omega
    have h3 := Fin.val_ne_of_ne hp.1
    have h4 := Fin.val_ne_of_ne hq.1
    exact Fin.ext (by omega)
  -- and none at a kept extremity
  have hDkept (z : Fin (2 * m)) (p : Fin (2 * n)) : ¬ D.Adj (lift z) p := by
    intro h
    simp only [hD, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact h.2 ⟨z.val / 2, by omega⟩ (hlift_val z).symm
    · exact h.2 ⟨z.val / 2, by omega⟩ (by rw [h.1]; exact (hlift_val z).symm)
  -- every vertex has at most two neighbours in `E`, and a kept extremity at most one
  have hEdeg (u : Fin (2 * n)) (p q r : Fin (2 * n)) (hp : E.Adj u p) (hq : E.Adj u q)
      (hr : E.Adj u r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : False := by
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hr with hr | hr
    · exact hpq (hG _ _ _ hp hq)
    · exact hpq (hG _ _ _ hp hq)
    · exact hpr (hG _ _ _ hp hr)
    · exact hqr (hDuniq _ _ _ hq hr)
    · exact hqr (hG _ _ _ hq hr)
    · exact hpr (hDuniq _ _ _ hp hr)
    · exact hpq (hDuniq _ _ _ hp hq)
    · exact hpq (hDuniq _ _ _ hp hq)
  have hEkept (z : Fin (2 * m)) (p q : Fin (2 * n)) (hp : E.Adj (lift z) p)
      (hq : E.Adj (lift z) q) : p = q := by
    rcases hp with hp | hp
    · rcases hq with hq | hq
      · exact hG _ _ _ hp hq
      · exact (hDkept z q hq).elim
    · exact (hDkept z p hp).elim
  -- the three kept extremities lie in one component of `E`, which is connected
  set C := E.connectedComponentMk (lift v) with hC
  have hmem (z : Fin (2 * m)) (hz : E.Reachable (lift v) (lift z)) : lift z ∈ C := by
    change E.connectedComponentMk (lift z) = C
    exact SimpleGraph.ConnectedComponent.eq.2 hz.symm
  let H := C.toSimpleGraph
  have hH : H.Connected := C.connected_toSimpleGraph
  have hHadj (a b : C) : H.Adj a b ↔ E.Adj a.1 b.1 := Iff.rfl
  have hdeg (a : C) : H.degree a ≤ 2 := by
    by_contra h
    obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.1 (not_le.1 h)
    rw [SimpleGraph.mem_neighborFinset] at hp hq hr
    exact hEdeg a.1 p.1 q.1 r.1 hp hq hr (fun h => hpq (Subtype.ext h))
      (fun h => hpr (Subtype.ext h)) (fun h => hqr (Subtype.ext h))
  let a : C := ⟨lift v, hmem v (SimpleGraph.Reachable.refl _)⟩
  let b : C := ⟨lift x, hmem x hx.2⟩
  let c : C := ⟨lift y, hmem y hy.2⟩
  have hkept (z : Fin (2 * m)) (hz : lift z ∈ C) : H.degree ⟨lift z, hz⟩ ≤ 1 := by
    by_contra h
    obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.1 (not_le.1 h)
    rw [SimpleGraph.mem_neighborFinset] at hp hq
    exact hpq (Subtype.ext (hEkept z p.1 q.1 hp hq))
  have hab : a ≠ b := fun h => hx.1 (hlift_inj (congrArg Subtype.val h))
  have hac : a ≠ c := fun h => hy.1 (hlift_inj (congrArg Subtype.val h))
  have hbc : b ≠ c := fun h => hxy (hlift_inj (congrArg Subtype.val h))
  have hS := card_le_two_of_connected H hH hdeg {a, b, c} (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hkept v _
    · exact hkept x _
    · exact hkept y _)
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton] at hS
  omega

/-- **Reduced genome of $A$.** For genomes $A$ and $B$ (main's
`Cslib.Bioinformatics.Rearrangement.SingleCut.Genome`), a matching $M$ of $GS_\sigma(A, B)$
induces the reduced genome $A^M$: each matched pair $e_i = (a, b)$ becomes one common gene $i$
(here the pairs of $M$ are numbered $0, \ldots, |M| - 1$), and the genes of $A$ that $M$ leaves
unmatched are deleted. A deleted gene is removed from its chromosome, so that the two extremities
on either side of a run of deleted genes become adjacent: two distinct extremities of $A^M$ are
adjacent when their extremities in $A$ are joined through deleted genes only (in $A$ and the
tail-to-head edges of the deleted genes).

The result is a genome (`isGenome_deleteGenes`), as $M$ matches each gene of $A$ at most once.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def reducedGenomeA (A : Genome nA) (σ : NormalizedSimilarity nA nB)
    (M : Finset (Fin nA × Fin nB)) (hM : IsMatching σ M) : Genome M.card :=
  ⟨deleteGenes A.1 A.2 (fun j => (matchedPair σ M hM j).1) fun i j h =>
      matchedPair_injective σ M hM
        (hM.left _ (matchedPair_mem σ M hM i) _ (matchedPair_mem σ M hM j) h),
    isGenome_deleteGenes A.2 fun i j h =>
      matchedPair_injective σ M hM
        (hM.left _ (matchedPair_mem σ M hM i) _ (matchedPair_mem σ M hM j) h)⟩

/-- **Reduced genome of $B$.** For genomes $A$ and $B$ (main's
`Cslib.Bioinformatics.Rearrangement.SingleCut.Genome`), a matching $M$ of $GS_\sigma(A, B)$
induces the reduced genome $B^M$: each matched pair $e_i = (a, b)$ becomes one common gene $i$
(here the pairs of $M$ are numbered $0, \ldots, |M| - 1$), and the genes of $B$ that $M$ leaves
unmatched are deleted. A deleted gene is removed from its chromosome, so that the two extremities
on either side of a run of deleted genes become adjacent: two distinct extremities of $B^M$ are
adjacent when their extremities in $B$ are joined through deleted genes only (in $B$ and the
tail-to-head edges of the deleted genes).

The result is a genome (`isGenome_deleteGenes`), as $M$ matches each gene of $B$ at most once.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def reducedGenomeB (B : Genome nB) (σ : NormalizedSimilarity nA nB)
    (M : Finset (Fin nA × Fin nB)) (hM : IsMatching σ M) : Genome M.card :=
  ⟨deleteGenes B.1 B.2 (fun j => (matchedPair σ M hM j).2) fun i j h =>
      matchedPair_injective σ M hM
        (hM.right _ (matchedPair_mem σ M hM i) _ (matchedPair_mem σ M hM j) h),
    isGenome_deleteGenes B.2 fun i j h =>
      matchedPair_injective σ M hM
        (hM.right _ (matchedPair_mem σ M hM i) _ (matchedPair_mem σ M hM j) h)⟩

/-- **Edge weights of the weighted adjacency graph.** In the weighted adjacency graph
$AG_\sigma(A^M, B^M)$ both edges of the common gene $i$, the edge of its tail $i^t$ and the edge
of its head $i^h$, inherit the weight $\sigma(e_i)$ of the matching edge $e_i$. The edges of the
adjacency graph are the gene extremities (`CSLibExt.Bioinformatics.Rearrangement.DCJDistance`),
so this is a weight on the extremities `Fin (2 * |M|)`.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def extremityWeight (σ : NormalizedSimilarity nA nB) (M : Finset (Fin nA × Fin nB))
    (hM : IsMatching σ M) (x : Fin (2 * M.card)) : ℝ :=
  σ.sim (matchedPair σ M hM ⟨x.val / 2, by omega⟩).1 (matchedPair σ M hM ⟨x.val / 2, by omega⟩).2

/-- **Number of edges of a component.** The components of the adjacency graph of two genomes on the
same genes are those of the union graph of their adjacencies on the extremities, and the edges of
a component are its extremities (`CSLibExt.Bioinformatics.Rearrangement.DCJDistance`): its number
of edges $|C|$ is its number of extremities.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def componentSize {m : ℕ} (A B : Genome m)
    (K : (A.1 ⊔ B.1).ConnectedComponent) : ℕ :=
  Nat.card {v // (A.1 ⊔ B.1).connectedComponentMk v = K}

open Classical in
/-- **Weight of a component.** For a weight `w` on the edges of the adjacency graph of two genomes
on the same genes, which are the gene extremities, the weight $w(C) = \sum_{e \in C} w(e)$ of a
component $C$ is the sum of the weights of its extremities.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def componentWeight {m : ℕ} (A B : Genome m)
    (w : Fin (2 * m) → ℝ) (K : (A.1 ⊔ B.1).ConnectedComponent) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => (A.1 ⊔ B.1).connectedComponentMk x = K), w x

open Classical in
/-- **Normalized component weight.** For two genomes $A$ and $B$ on the same genes and a weight
on the edges of their adjacency graph, the normalized total weight of its components: the sum of
$w(C)/|C|$ over the cycles $C$, of $w(C)/(|C| + 1)$ over the odd paths and of $w(C)/(|C| + 2)$
over the even paths, a path being odd or even according to its number of edges.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def normalizedComponentWeight {m : ℕ} (A B : Genome m) (w : Fin (2 * m) → ℝ) : ℝ :=
  letI := Fintype.ofFinite (A.1 ⊔ B.1).ConnectedComponent
  ∑ K : (A.1 ⊔ B.1).ConnectedComponent, componentWeight A B w K /
    ((componentSize A B K : ℝ) +
      if IsCycleComponent A.1 B.1 K then 0
      else if IsOddPathComponent A.1 B.1 K then 1 else 2)

/-- **Family-free DCJ similarity of a matching.** For genomes $A$ and $B$ (main's
`Cslib.Bioinformatics.Rearrangement.SingleCut.Genome`), a normalized similarity
$\sigma$ and a matching $M$ of $GS_\sigma(A, B)$, the family-free DCJ similarity $s_\sigma(A^M,
B^M)$ is the normalized total weight of the components of the weighted adjacency graph
$AG_\sigma(A^M, B^M)$:

$$
s_\sigma(A^M, B^M) = \sum_{C \text{ a cycle}} \frac{w(C)}{|C|} +
  \sum_{C \text{ an odd path}} \frac{w(C)}{|C| + 1} +
  \sum_{C \text{ an even path}} \frac{w(C)}{|C| + 2},
$$

where $|C|$ is the number of edges of $C$ and $w(C)$ the sum of their weights.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def ffdcjSimilarityOf (A : Genome nA) (B : Genome nB) (σ : NormalizedSimilarity nA nB)
    (M : Finset (Fin nA × Fin nB)) (hM : IsMatching σ M) : ℝ :=
  normalizedComponentWeight (reducedGenomeA A σ M hM) (reducedGenomeB B σ M hM)
    (extremityWeight σ M hM)

-- Some matching of maximum size is maximal, so maximal matchings exist.
theorem exists_isMaximalMatching (σ : NormalizedSimilarity nA nB) :
    ∃ M, IsMaximalMatching σ M := by
  classical
  have hne : (Finset.univ.filter (IsMatching σ)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by simp, by simp, by simp⟩⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  refine ⟨M, (Finset.mem_filter.1 hM).2, fun M' hM' hsub => ?_⟩
  exact (Finset.eq_of_subset_of_card_le hsub
    (hmax M' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hM'⟩))).ge

open Classical in
/-- **Family-free DCJ similarity.** For genomes $A$ and $B$ (main's
`Cslib.Bioinformatics.Rearrangement.SingleCut.Genome`) and a normalized similarity $\sigma$,
the family-free DCJ similarity is the largest family-free DCJ similarity of a maximal matching,

$$
s_{\mathrm{FFDCJ}}(A, B) = \max_{M \in \mathbb M} s_\sigma(A^M, B^M),
$$

where $\mathbb M$ is the set of maximal matchings of $GS_\sigma(A, B)$
(`exists_isMaximalMatching`).

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`genome-rearrangements/dcj-indel-distance-of-natural-genomes/`
`family-free-genome-rearrangement-distances/np-hardness-of-the-family-free-dcj-similarity.md`,
which credits [F. V. Martinez, P. Feijão, M. D. V. Braga and J. Stoye, *On the family-free DCJ
distance and similarity* (the section "The family-free DCJ similarity" (definition of $s_\sigma$
and problem FFDCJ-SIMILARITY) and Theorem 3)][martinez2015familyfree] (not read; unverified). -/
noncomputable def ffdcjSimilarity (A : Genome nA) (B : Genome nB)
    (σ : NormalizedSimilarity nA nB) : ℝ :=
  (Finset.univ.filter (IsMaximalMatching σ)).attach.sup'
    (by
      obtain ⟨M, hM⟩ := exists_isMaximalMatching σ
      exact ⟨⟨M, Finset.mem_filter.2 ⟨Finset.mem_univ _, hM⟩⟩, Finset.mem_attach _ _⟩)
    fun M => ffdcjSimilarityOf A B σ M.1 (Finset.mem_filter.1 M.2).2.1

-- A real number is at most the family-free DCJ similarity exactly when some maximal matching
-- attains it.
theorem le_ffdcjSimilarity_iff (A : Genome nA) (B : Genome nB) (σ : NormalizedSimilarity nA nB)
    (k : ℝ) :
    k ≤ ffdcjSimilarity A B σ ↔
      ∃ M, ∃ hM : IsMaximalMatching σ M, k ≤ ffdcjSimilarityOf A B σ M hM.1 := by
  classical
  unfold ffdcjSimilarity
  rw [Finset.le_sup'_iff]
  constructor
  · rintro ⟨⟨M, hM⟩, _, hk⟩
    exact ⟨M, (Finset.mem_filter.1 hM).2, hk⟩
  · rintro ⟨M, hM, hk⟩
    exact ⟨⟨M, Finset.mem_filter.2 ⟨Finset.mem_univ _, hM⟩⟩, Finset.mem_attach _ _, hk⟩

end Cslib.Bioinformatics.Rearrangement.FamilyFreeDCJ
