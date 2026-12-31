/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Berge.Rook
public import MathlibExt.Combinatorics.SimpleGraph.RookGraph

/-! # Berge graphs with a three by three rook

The three by three rook is the line graph of the complete bipartite graph with three vertices on
each side. It is isomorphic to its complement. If it is induced in a finite Berge graph, then the
graph is the rook itself, or it has a balanced skew partition, or a nondegenerate line graph of a
bipartite subdivided tetrahedron occurs in the graph or in its complement.

## Map of the first chapter

This file closes the first of five chapters of the proof that finite Berge graphs are perfect. The
others are closed by `EvenPairs`, `LineOutcome`, `StaircaseOutcome` and `StrongPerfectGraph`. Each
of these files begins with a map of its chapter, and the last one has a map of the whole proof.

The proof is an induction. It assumes that all Berge graphs with fewer vertices are perfect, and
also those with as many vertices and fewer missing edges. A finite graph is tight if its chromatic
number equals its clique number; so smaller Berge graphs are tight, and all proper induced subgraphs
are perfect. Certain structures then make a finite Berge graph or its complement tight. One of these
structures exists in the graph or in its complement, unless the graph is complete. To find it, the
proof excludes seven kinds of induced subgraphs one after the other. This chapter contains the
tools, most of the results on tightness, and one of the exclusions. File names are relative to the
folder `Berge`, and numbers refer to the reference below.

* **Paths and cycles.** `InducedSeq` describes induced paths and cycles by sequences of vertices.
  `BalancedPair`, `InducedSeqLemmas`, `TriangleLinks`, `Attachments` and `PathAntipath` prove 2.2 to
  2.10 and 3.2, some of them in a weaker form. Several of them concern paths, cycles and triangles
  next to a set of vertices that is connected in the complement; 2.6 and 2.7 are about balanced
  pairs of sets. Most rest on 2.1, the lemma of Roussel and Rubio (`IsBerge.odd_path_attachment` in
  `BergeOddPath`, one folder above).
* **Skew partitions.** A finite Berge graph with a loose skew partition has a balanced one, too
  (4.2, `IsLooseSkewPartition.exists_isBalancedSkewPartition` in `LooseSkewPartition`). Many steps
  in all chapters end with this.
* **Tight graphs.** Take a finite Berge graph whose proper induced subgraphs are perfect, and
  suppose that all smaller Berge graphs are tight. Then the graph is tight if it has a star cutset,
  a weak two-join or a proper homogeneous pair (`StarSplit.tight` and `Seam.tight` in `Outcomes`,
  `ProperPair.tight` in `HomogeneousPair`). A balanced skew partition makes it or its complement
  tight (`HasBalancedSkewPartition.split`, `BalancedSkew.marked` and `MarkedSplit.tight` in
  `SkewTight`). A dominant pair makes it tight if the graph becomes perfect when the two vertices
  are joined by an edge (`DominantPair.tight` in `DominantPair`). Finite bipartite graphs, line
  graphs of bipartite graphs and double split graphs are tight in any case (`Outcomes`).
* **Configurations.** `Configurations` defines long prisms, double diamonds, odd wheels and the two
  kinds of line graphs of bipartite subdivided tetrahedra that are excluded later, and `Prism`
  defines even prisms. `Prism`, `PrismJumps`, `PrismAttachments` and `PrismInner` prove 7.2 on the
  lengths of the three paths of a prism and 10.1 to 10.4 on connected sets outside a prism.
  `HoleAntihole` proves 3.3 on a hole and an antipath over one of its edges. Together with `Slender`
  it also proves 15.4 to 15.7, for the Berge graphs such that long prisms, double diamonds and line
  graphs of bipartite subdivided tetrahedra occur neither in the graph nor in its complement.
* **The rook graph.** Suppose that nondegenerate line graphs of bipartite subdivided tetrahedra are
  excluded on both sides. Then an induced three by three rook in a finite Berge graph is the whole
  graph, or it gives a balanced skew partition. Both are structures that the induction can use. The
  last chapter takes this from `IsBerge.rook_or_skew` in `Rook`.

**How the chapters fit.** Every exclusion has as hypotheses what must be excluded before it, so the
chapters need not follow the order of the exclusions. The second chapter treats even prisms, double
diamonds and the graphs that remain in the end. The third treats nondegenerate line graphs of
bipartite subdivided tetrahedra, which come first in the order of the proof. The fourth treats the
degenerate ones and long prisms. The fifth treats odd wheels, puts the exclusions in their order
(`Structure`) and completes the induction.

## References

* [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
  (Section 5)][chudnovsky2006strong]
-/

public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- Two cells are adjacent in `rookGraph 3 3` exactly when their numbers are adjacent in
`rookGrid`. -/
private theorem cell_adj (i j : Fin 9) :
    (rookGraph 3 3).Adj ((finProdFinEquiv (m := 3) (n := 3)).symm i)
      ((finProdFinEquiv (m := 3) (n := 3)).symm j) ↔ rookGrid.Adj i j := by
  revert i j
  decide +kernel

/-- Numbering the cells of the three by three board row by row identifies `rookGrid`, a graph on
nine numbers, with the rook graph `rookGraph 3 3`, a graph on pairs of a row and a column. -/
private def rookGridIso : rookGrid ≃g rookGraph 3 3 where
  toEquiv := (finProdFinEquiv (m := 3) (n := 3)).symm
  map_rel_iff' {i j} := cell_adj i j

/-- **The three by three rook.** Let the rook graph of the three by three board be induced in a
finite Berge graph `G`. Then `G` is this rook graph, or `G` has a balanced skew partition, or
`HasProperTetraLine` holds for `G` or for its complement: some bipartite subdivision of the complete
graph on four vertices has its line graph induced there, and every cycle through all four corners is
subdivided.

This is 5.4 of the reference, where the rook is described as the line graph of `K₃,₃`. The printed
statement also allows a two-join, which does not occur here.

Source: [M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*
(5.4)][chudnovsky2006strong]. -/
theorem _root_.SimpleGraph.IsBerge.outcome_of_rook [Finite V] (hG : IsBerge G)
    (r : rookGraph 3 3 ↪g G) :
    Nonempty (rookGraph 3 3 ≃g G) ∨ HasProperTetraLine G ∨ HasProperTetraLine Gᶜ ∨
        HasBalancedSkewPartition G := by
  by_cases h : HasProperTetraLine G
  · exact .inr (.inl h)
  by_cases h' : HasProperTetraLine Gᶜ
  · exact .inr (.inr (.inl h'))
  rcases hG.rook_or_skew (r.comp rookGridIso.toEmbedding) (fun b => h b.properTetra)
    fun b => h' b.properTetra with s | s
  · have onto : Function.Surjective r := fun v => by
      obtain ⟨i, e⟩ := s v
      exact ⟨rookGridIso i, e⟩
    exact .inl ⟨⟨Equiv.ofBijective r ⟨r.injective, onto⟩, r.map_adj_iff⟩⟩
  · exact .inr (.inr (.inr s))

end SimpleGraph.Berge
