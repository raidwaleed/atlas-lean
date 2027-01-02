/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.UnrootedTreeBasedNetworks
public import MathlibExt.Combinatorics.Graph.Blob

/-!
# Level bound for unrooted tree-based networks

A binary unrooted phylogenetic network on a finite non-empty set $X$ of leaves is a finite connected
simple graph in which every vertex has degree $1$ or $3$ and the vertices of degree $1$ are exactly
the elements of $X$. It is tree-based when it has a spanning tree whose vertices of degree $1$ are
exactly the elements of $X$. The target `treeBased_levelBound` states three results on these
networks. A network is tree-based exactly when the network of each of its blobs with at least two
vertices is tree-based. A tree-based network is proper and has at least two leaves. Every proper
network of level at most $4$ is tree-based, and for each $k \ge 5$ some proper network of level
exactly $k$ is not.

## Main definitions

* `IsBinaryNetwork`: binary unrooted phylogenetic networks.
* `IsProper`: the networks in which deleting any cut edge leaves a leaf on each side.
* `IsLevel`: the networks in which, from every blob with at least two vertices, one can delete at
  most $k$ edges and obtain a tree.

Unrooted phylogenetic networks, spanning trees with prescribed vertices of degree $1$
(`LooselyTreeBased`) and the network of a blob (`blobNetwork`) are those of
`Domains.Biology.Phylogenetics.UnrootedTreeBasedNetworks`; blobs are those of `Graph.IsBlob`, taken
in the multigraph `Graph.ofSimpleGraph N` of a simple graph `N`.

## References

* A. Francis, K. T. Huber and V. Moulton, *Tree-based unrooted phylogenetic networks*, Bulletin of
  Mathematical Biology (2018), Section 2, https://doi.org/10.1007/s11538-017-0381-3
  (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.UnrootedNetworkLevelBoundWanted

open Domains.Biology.Phylogenetics.UnrootedTreeBasedNetworks

variable {V : Type*}

/-- **Binary unrooted phylogenetic network.** A graph $N$ on a vertex set $V$ is a binary unrooted
phylogenetic network on a set $X \subseteq V$ of leaves when $V$ is finite, $X$ is non-empty, $N$ is
connected, every vertex has degree $1$ or $3$, and the vertices of degree $1$ are exactly the
elements of $X$. The graph is simple, and the degree of a vertex is the number of its neighbours.
In particular the graph with a single vertex is not such a network, as its vertex has degree $0$.

Source: A. Francis, K. T. Huber and V. Moulton, *Tree-based unrooted phylogenetic networks*,
Bulletin of Mathematical Biology (2018), Section 2, https://doi.org/10.1007/s11538-017-0381-3
(not read; unverified). -/
structure IsBinaryNetwork (N : SimpleGraph V) (X : Set V) : Prop
    extends IsPhylogeneticNetwork N X where
  /-- Every vertex has degree `1` or `3`. -/
  encard_neighborSet (v : V) : (N.neighborSet v).encard = 1 ∨ (N.neighborSet v).encard = 3

/-- **Proper network.** Let $N$ be a graph on a vertex set $V$ and $X \subseteq V$; for a
phylogenetic network, $X$ is its set of leaves. $N$ is proper when for every cut edge $uv$ of $N$
(an edge whose deletion leaves no path from $u$ to $v$), some element of $X$ is still joined to $u$
by a path after the deletion of $uv$. The condition is asked of the edge in both directions, so both
ends keep an element of $X$ on their side: deleting a cut edge of a connected $N$ splits $X$ into
two non-empty parts.

Source: A. Francis, K. T. Huber and V. Moulton, *Tree-based unrooted phylogenetic networks*,
Bulletin of Mathematical Biology (2018), Section 2, https://doi.org/10.1007/s11538-017-0381-3
(not read; unverified). -/
def IsProper (N : SimpleGraph V) (X : Set V) : Prop :=
  ∀ u v, N.Adj u v → N.IsBridge s(u, v) → ∃ x ∈ X, (N.deleteEdges {s(u, v)}).Reachable u x

/-- **Level of an unrooted network.** Let $N$ be a graph on a vertex set $V$ and $k$ a natural
number. A blob of $N$ is a connected subgraph of $N$ that contains no cut edge of $N$ and is maximal
with these two properties. $N$ is level-$k$ when from every blob of $N$ with at least two vertices
one can delete at most $k$ edges and obtain a tree on all the vertices of the blob. In particular, a
graph whose blobs are all single vertices is level-$k$ for every $k$, and a level-$k$ graph is
level-$l$ for every $l \ge k$.

Source: A. Francis, K. T. Huber and V. Moulton, *Tree-based unrooted phylogenetic networks*,
Bulletin of Mathematical Biology (2018), Section 2, https://doi.org/10.1007/s11538-017-0381-3
(not read; unverified). -/
def IsLevel (N : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ B : Graph V (Sym2 V), (Graph.ofSimpleGraph N).IsBlob B → B.vertexSet.Nontrivial →
    ∃ F ⊆ B.edgeSet, F.encard ≤ k ∧ (B.deleteEdges F).toSimpleGraph.IsTree

/-- **Level bound for unrooted tree-based networks.** A binary unrooted phylogenetic network on $X$
is a finite connected simple graph $N$ in which every vertex has degree $1$ or $3$ and the vertices
of degree $1$ are exactly the elements of the non-empty set $X$. It is tree-based when it has a
spanning tree whose vertices of degree $1$ are exactly the elements of $X$. A blob of $N$ is a
maximal connected subgraph without cut edges of $N$.

1. (Blobs.) For a blob $B$ of $N$ with at least two vertices, let $B_N$ be $B$ together with the cut
   edges of $N$ that have an end in $B$; the ends of these edges outside $B$ are its leaves. Then
   $N$ is tree-based on $X$ if and only if $B_N$ is tree-based on its leaves for every blob $B$ of
   $N$ with at least two vertices.
2. (Properness.) If $N$ is tree-based on $X$, then $N$ is proper: deleting any cut edge of $N$
   leaves an element of $X$ on each side. If $X = \{x\}$ has a single element, then $N$ is not
   tree-based on $X$. The graph with a single vertex is not a network in this sense, because its
   vertex has degree $0$.
3. (Level bound.) Suppose that $N$ is proper and that $k \le 4$. If from every blob of $N$ with at
   least two vertices one can delete at most $k$ edges and obtain a tree on the vertices of the blob
   ($N$ is level-$k$), then $N$ is tree-based on $X$. For every $k \ge 5$ there are a finite set $X$
   and a proper binary unrooted phylogenetic network on $X$ that is level-$k$, is not level-$j$ for
   any $j < k$, and is not tree-based on $X$.

Source: A. Francis, K. T. Huber and V. Moulton, *Tree-based unrooted phylogenetic networks*,
Bulletin of Mathematical Biology (2018), Section 2 (Proposition 1, Observation 1, Lemmas 2–3,
Theorem 1 and Remark 1), https://doi.org/10.1007/s11538-017-0381-3 (not read; unverified). -/
public theorem_wanted treeBased_levelBound :
    (∀ (V : Type*) (N : SimpleGraph V) (X : Set V), IsBinaryNetwork N X →
      (LooselyTreeBased N X ↔ ∀ B : Graph V (Sym2 V), (Graph.ofSimpleGraph N).IsBlob B →
        B.vertexSet.Nontrivial → LooselyTreeBased (blobNetwork N B) {a | a.1 ∉ B.vertexSet}) ∧
      (LooselyTreeBased N X → IsProper N X) ∧
      (∀ x, X = {x} → ¬ LooselyTreeBased N X) ∧
      ∀ k ≤ 4, IsProper N X → IsLevel N k → LooselyTreeBased N X) ∧
    ∀ k : ℕ, 5 ≤ k → ∃ (n : ℕ) (N : SimpleGraph (Fin n)) (X : Set (Fin n)),
      IsBinaryNetwork N X ∧ IsProper N X ∧ IsLevel N k ∧ (∀ j < k, ¬ IsLevel N j) ∧
        ¬ LooselyTreeBased N X

end WantedExt.Biology.Phylogenetics.UnrootedNetworkLevelBoundWanted
