/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.OrchardNetworks
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Undirected orchard networks and orchard orientations

## Main definitions

* `UNetworkData`: the raw data of an undirected network: vertices, a simple graph, taxa and leaf
  labels.
* `IsUndirectedBinaryNetwork`: an undirected binary phylogenetic network.
* `uSuppress`: the suppression of a vertex of degree two.
* `IsUReduciblePair`: a reducible ordered pair of leaves (a cherry, a 2-chain, or the only edge).
* `UReduces`: the network obtained by reducing a reducible pair and suppressing vertices of
  degree two.
* `IsUndirectedOrchard`: an undirected binary network that reduces to a single vertex.
* `IsOrientation`: an orientation of an undirected network, a rooted network on the vertex type
  `V ⊕ Fin 2`.
* `IsOrchardOrientation`: an orientation that is a rooted binary orchard network.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.UndirectedOrchards

open WantedExt.Biology.OrchardNetworksWanted

variable {V X : Type*}

/-- **Raw data of an undirected network.** A finite set `vertices` of vertices drawn from an
ambient type `V`, a simple graph `graph` on `V`, a finite set `taxa` of taxa in `X`, and a partial
labelling `label : V → Option X`. No condition relates these fields;
`IsUndirectedBinaryNetwork` says when they form an undirected binary phylogenetic network. The
vertices form a finite subset of a fixed type, as for main's rooted
`WantedExt.Biology.OrchardNetworksWanted.NetworkData`, so that the reductions, which delete
vertices and edges, stay within one type. Main's undirected networks do not fit this:
`Domains.Biology.Phylogenetics.RootEdgeNetwork` (edge-rooted) uses the whole vertex type, and
`Cslib.Bioinformatics.Phylogenetics.HardwiredParsimony.IsUnrootedPhylogeneticNetwork`, on a
multigraph whose nodes are the internal nodes and the leaves `I ⊕ X`, uses its whole node type
with the taxa as leaves, is not specific to binary networks, and asks each leaf to have degree
exactly $1$, which excludes the single-vertex network.

Source: as defined on the repository page `graph/roadmap/Biology/phylogenetics/`
`phylogenetic-networks/orchard-phylogenetic-networks/`
`undirected-orchards-via-orchard-orientations.md`, which credits [J. Dempsey, L. van Iersel,
M. Jones, Y. Murakami and N. Zeh, *A wild sheep chase through an orchard* (Section 2, Theorem
2.1)][dempseyWildSheepChaseArxiv] (not read; unverified); [published as *Journal of Computer and
System Sciences* 165 (2027), 103879][dempsey2027wild] (not read; unverified). -/
structure UNetworkData (V X : Type*) where
  /-- The vertices of the network. -/
  vertices : Finset V
  /-- The edges of the network, as a simple graph on the ambient type. -/
  graph : SimpleGraph V
  /-- The taxa that label the leaves. -/
  taxa : Finset X
  /-- The label of each vertex, `none` for an unlabelled vertex. -/
  label : V → Option X

-- The number of neighbours of a vertex: Mathlib's `SimpleGraph.degree`.
@[nolint docBlame]
noncomputable def udegree [Fintype V] (U : UNetworkData V X) (v : V) : ℕ := by
  classical
  exact U.graph.degree v

-- A leaf: a vertex of degree at most one.
@[nolint docBlame]
def IsULeaf [Fintype V] (U : UNetworkData V X) (v : V) : Prop :=
  v ∈ U.vertices ∧ udegree U v ≤ 1

/-- **Undirected binary phylogenetic network.** `U` is an undirected binary phylogenetic network
on the taxa `U.taxa`: a simple connected graph on its vertices `U.vertices` (every edge joins two
of them, and any two of them are joined by a path) whose vertices of degree at most $1$ are its
*leaves*, labelled bijectively by `U.taxa`, and whose other vertices have degree $3$. Exactly the
leaves carry a label, every label lies in `U.taxa`, and each taxon labels exactly one vertex.
The single vertex labelled by the one taxon is such a network.

Source: as defined on the repository page `graph/roadmap/Biology/phylogenetics/`
`phylogenetic-networks/orchard-phylogenetic-networks/`
`undirected-orchards-via-orchard-orientations.md`, which credits [J. Dempsey, L. van Iersel,
M. Jones, Y. Murakami and N. Zeh, *A wild sheep chase through an orchard* (Section 2, Theorem
2.1)][dempseyWildSheepChaseArxiv] (not read; unverified); [published as *Journal of Computer and
System Sciences* 165 (2027), 103879][dempsey2027wild] (not read; unverified). -/
def IsUndirectedBinaryNetwork [Fintype V] (U : UNetworkData V X) : Prop :=
  (∀ u v, U.graph.Adj u v → u ∈ U.vertices ∧ v ∈ U.vertices) ∧
  U.vertices.Nonempty ∧
  (∀ u ∈ U.vertices, ∀ v ∈ U.vertices, U.graph.Reachable u v) ∧
  (∀ v ∈ U.vertices, udegree U v ≤ 1 ∨ udegree U v = 3) ∧
  (∀ v, (∃ a, U.label v = some a) ↔ IsULeaf U v) ∧
  (∀ v a, U.label v = some a → a ∈ U.taxa) ∧
  (∀ a, a ∈ U.taxa ↔ ∃! v, U.label v = some a)

/-- **Suppressing a vertex of degree two.** For a vertex `v` of degree $2$ of an undirected
network `U` with distinct neighbours `a` and `b`, remove `v` and its two edges and join `a` and
`b` by an edge. When `a` and `b` are already adjacent the result has the edge `ab` once, as the
graph is simple.

The page suppresses a vertex of degree $2$ with neighbours `a` and `b`; these hypotheses are
arguments of the definition, and its formula does not use them.

Source: as defined on the repository page `graph/roadmap/Biology/phylogenetics/`
`phylogenetic-networks/orchard-phylogenetic-networks/`
`undirected-orchards-via-orchard-orientations.md`, which credits [J. Dempsey, L. van Iersel,
M. Jones, Y. Murakami and N. Zeh, *A wild sheep chase through an orchard* (Section 2, Theorem
2.1)][dempseyWildSheepChaseArxiv] (not read; unverified); [published as *Journal of Computer and
System Sciences* 165 (2027), 103879][dempsey2027wild] (not read; unverified). -/
noncomputable def uSuppress [Fintype V] (U : UNetworkData V X) (v a b : V)
    (_hv : udegree U v = 2) (_ha : U.graph.Adj v a) (_hb : U.graph.Adj v b) (_hab : a ≠ b) :
    UNetworkData V X := by
  classical
  exact { U with
    vertices := U.vertices.erase v
    graph := SimpleGraph.fromRel fun u w => u ≠ v ∧ w ≠ v ∧ (U.graph.Adj u w ∨ (u = a ∧ w = b)) }

-- One suppression of an unlabelled vertex of degree two.
@[nolint docBlame]
def USuppressionStep [Fintype V] (U M : UNetworkData V X) : Prop :=
  ∃ v a b, ∃ (hv : udegree U v = 2) (ha : U.graph.Adj v a) (hb : U.graph.Adj v b) (hab : a ≠ b),
    v ∈ U.vertices ∧ U.label v = none ∧ M = uSuppress U v a b hv ha hb hab

-- No vertex has degree two.
@[nolint docBlame]
def IsUSuppressed [Fintype V] (U : UNetworkData V X) : Prop :=
  ∀ v ∈ U.vertices, udegree U v ≠ 2

-- Delete the leaf `x` with its edges (Mathlib's `SimpleGraph.deleteIncidenceSet`), its label and
-- its taxon.
@[nolint docBlame]
noncomputable def uDeleteLeaf (U : UNetworkData V X) (x : V) : UNetworkData V X := by
  classical
  exact { vertices := U.vertices.erase x
          graph := U.graph.deleteIncidenceSet x
          taxa := U.taxa.filter fun a => U.label x ≠ some a
          label := Function.update U.label x none }

-- Delete the edge `pq`.
@[nolint docBlame]
def uDeleteEdge (U : UNetworkData V X) (p q : V) : UNetworkData V X :=
  { U with graph := U.graph.deleteEdges {s(p, q)} }

/-- **Reducible pair of leaves.** In an undirected binary phylogenetic network `U`, an ordered pair
of distinct leaves $(x, y)$ is reducible if (i) $x$ and $y$ have a common neighbour (a *cherry*),
(ii) the neighbours of $x$ and $y$ are joined by an edge that is not a cut edge (a *2-chain*; a cut
edge is an edge whose removal disconnects the network, Mathlib's `SimpleGraph.IsBridge`), or
(iii) $\{x, y\}$ is the network's only edge.

The page defines reducible pairs in an undirected binary phylogenetic network; this hypothesis is
an argument of the definition, and its formula does not use it.

Source: as defined on the repository page `graph/roadmap/Biology/phylogenetics/`
`phylogenetic-networks/orchard-phylogenetic-networks/`
`undirected-orchards-via-orchard-orientations.md`, which credits [J. Dempsey, L. van Iersel,
M. Jones, Y. Murakami and N. Zeh, *A wild sheep chase through an orchard* (Section 2, Theorem
2.1)][dempseyWildSheepChaseArxiv] (not read; unverified); [published as *Journal of Computer and
System Sciences* 165 (2027), 103879][dempsey2027wild] (not read; unverified). -/
def IsUReduciblePair [Fintype V] (U : UNetworkData V X) (_hU : IsUndirectedBinaryNetwork U)
    (x y : V) : Prop :=
  x ≠ y ∧ IsULeaf U x ∧ IsULeaf U y ∧
    ((∃ p, U.graph.Adj p x ∧ U.graph.Adj p y) ∨
      (∃ px py, U.graph.Adj x px ∧ U.graph.Adj y py ∧ U.graph.Adj px py ∧
        ¬ U.graph.IsBridge s(px, py)) ∨
      (U.graph.Adj x y ∧ ∀ u w, U.graph.Adj u w → s(u, w) = s(x, y)))

/-- **Reducing a pair of leaves.** `M` is obtained from the undirected binary phylogenetic network
`U` by reducing the ordered pair of leaves $(x, y)$: if $(x, y)$ is a cherry ($x$ and $y$ have a
common neighbour), delete $x$; if it is a 2-chain (the neighbours $p_x$ of $x$ and $p_y$ of $y$
are joined by an edge that is not a cut edge), delete the edge $p_x p_y$; if $\{x, y\}$ is the
network's only edge, delete $x$. Deleting $x$ removes it with its edge, its label and its taxon.
Then suppress unlabelled vertices of degree $2$ one at a time until no vertex of `M` has degree
$2$.

The page defines reductions in an undirected binary phylogenetic network; this hypothesis is an
argument of the definition, and its formula does not use it.

Source: as defined on the repository page `graph/roadmap/Biology/phylogenetics/`
`phylogenetic-networks/orchard-phylogenetic-networks/`
`undirected-orchards-via-orchard-orientations.md`, which credits [J. Dempsey, L. van Iersel,
M. Jones, Y. Murakami and N. Zeh, *A wild sheep chase through an orchard* (Section 2, Theorem
2.1)][dempseyWildSheepChaseArxiv] (not read; unverified); [published as *Journal of Computer and
System Sciences* 165 (2027), 103879][dempsey2027wild] (not read; unverified). -/
def UReduces [Fintype V] (U : UNetworkData V X) (_hU : IsUndirectedBinaryNetwork U) (x y : V)
    (M : UNetworkData V X) : Prop :=
  x ≠ y ∧ IsULeaf U x ∧ IsULeaf U y ∧
    ∃ K : UNetworkData V X,
      (((∃ p, U.graph.Adj p x ∧ U.graph.Adj p y) ∨
          (U.graph.Adj x y ∧ ∀ u w, U.graph.Adj u w → s(u, w) = s(x, y))) ∧
          K = uDeleteLeaf U x ∨
        ∃ px py, U.graph.Adj x px ∧ U.graph.Adj y py ∧ U.graph.Adj px py ∧
          ¬ U.graph.IsBridge s(px, py) ∧ K = uDeleteEdge U px py) ∧
      Relation.ReflTransGen USuppressionStep K M ∧ IsUSuppressed M

-- One reduction between undirected binary phylogenetic networks.
@[nolint docBlame]
def UReductionStep [Fintype V] (U M : UNetworkData V X) : Prop :=
  ∃ hU : IsUndirectedBinaryNetwork U, IsUndirectedBinaryNetwork M ∧ ∃ x y, UReduces U hU x y M

-- The network with a single vertex.
@[nolint docBlame]
def IsSingleVertex [Fintype V] (U : UNetworkData V X) : Prop :=
  IsUndirectedBinaryNetwork U ∧ ∃ v, U.vertices = {v}

/-- **Undirected orchard.** An undirected binary phylogenetic network `U` is an orchard if some
sequence of reductions of reducible pairs, each between undirected binary phylogenetic networks,
reduces it to a single vertex.

The page defines orchards among undirected binary phylogenetic networks; this hypothesis is an
argument of the definition, and its formula does not use it.

Source: as defined on the repository page `graph/roadmap/Biology/phylogenetics/`
`phylogenetic-networks/orchard-phylogenetic-networks/`
`undirected-orchards-via-orchard-orientations.md`, which credits [J. Dempsey, L. van Iersel,
M. Jones, Y. Murakami and N. Zeh, *A wild sheep chase through an orchard* (Section 2, Theorem
2.1)][dempseyWildSheepChaseArxiv] (not read; unverified); [published as *Journal of Computer and
System Sciences* 165 (2027), 103879][dempsey2027wild] (not read; unverified). -/
def IsUndirectedOrchard [Fintype V] (U : UNetworkData V X) (_hU : IsUndirectedBinaryNetwork U) :
    Prop :=
  ∃ T : UNetworkData V X, Relation.ReflTransGen UReductionStep U T ∧ IsSingleVertex T

/-- **Orientation of an undirected network.** A rooted network `N` on the vertex type `V ⊕ Fin 2`
is an orientation of the undirected binary phylogenetic network `U` if it keeps the vertices of `U`
(as `Sum.inl`), their labels and the taxa, has the root $\rho$ = `Sum.inr 0`, and either

* `U` has an edge $ab$, and `N` subdivides it with the new vertex $v$ = `Sum.inr 1`, adds the arc
  $(\rho, v)$, and directs all edges: every edge of `U` other than $ab$ and each of the edges
  $va$ and $vb$ becomes an arc in exactly one direction, and `N` has no other arcs; or
* `U` has no edge and its single vertex is $u$, and `N` has only the vertices $\rho$ and $u$ and
  the arc $(\rho, u)$.

The two new vertices live in `V ⊕ Fin 2`, outside the vertices of `U`: an orientation always adds
a root and, for a network with an edge, a subdivision vertex, and the ambient type `V` of `U` may
have no elements to spare.

The page defines orientations of undirected binary phylogenetic networks; this hypothesis is an
argument of the definition, and its formula does not use it.

Source: as defined on the repository page `graph/roadmap/Biology/phylogenetics/`
`phylogenetic-networks/orchard-phylogenetic-networks/`
`undirected-orchards-via-orchard-orientations.md`, which credits [J. Dempsey, L. van Iersel,
M. Jones, Y. Murakami and N. Zeh, *A wild sheep chase through an orchard* (Section 2, Theorem
2.1)][dempseyWildSheepChaseArxiv] (not read; unverified); [published as *Journal of Computer and
System Sciences* 165 (2027), 103879][dempsey2027wild] (not read; unverified). -/
def IsOrientation [Fintype V] (U : UNetworkData V X) (_hU : IsUndirectedBinaryNetwork U)
    (N : NetworkData (V ⊕ Fin 2) X) : Prop := by
  classical
  exact N.root = Sum.inr 0 ∧ N.taxa = U.taxa ∧ (∀ u, N.label (Sum.inl u) = U.label u) ∧
    (∀ i, N.label (Sum.inr i) = none) ∧
    ((∃ a b, U.graph.Adj a b ∧
        N.vertices = U.vertices.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr 0, Sum.inr 1} ∧
        N.graph.Adj (Sum.inr 0) (Sum.inr 1) ∧
        (∀ p q, ¬ (N.graph.Adj p q ∧ N.graph.Adj q p)) ∧
        ∀ p q, (N.graph.Adj p q ∨ N.graph.Adj q p) ↔
          ((p = Sum.inr 0 ∧ q = Sum.inr 1) ∨ (p = Sum.inr 1 ∧ q = Sum.inr 0) ∨
            (p = Sum.inr 1 ∧ (q = Sum.inl a ∨ q = Sum.inl b)) ∨
            (q = Sum.inr 1 ∧ (p = Sum.inl a ∨ p = Sum.inl b)) ∨
            ∃ u w, p = Sum.inl u ∧ q = Sum.inl w ∧ U.graph.Adj u w ∧ s(u, w) ≠ s(a, b))) ∨
      ((∀ a b, ¬ U.graph.Adj a b) ∧ ∃ u, U.vertices = {u} ∧
        N.vertices = {Sum.inr 0, Sum.inl u} ∧
        ∀ p q, N.graph.Adj p q ↔ p = Sum.inr 0 ∧ q = Sum.inl u))

/-- **Orchard orientation.** An orientation `N` of the undirected binary phylogenetic network `U`
is an orchard orientation if it is a rooted binary orchard network: a binary phylogenetic network
(`WantedExt.Biology.OrchardNetworksWanted.IsBinary`) that cherry and reticulated-cherry reductions
reduce to a single arc from its root to its only leaf
(`WantedExt.Biology.OrchardNetworksWanted.IsOrchard`).

Source: as defined on the repository page `graph/roadmap/Biology/phylogenetics/`
`phylogenetic-networks/orchard-phylogenetic-networks/`
`undirected-orchards-via-orchard-orientations.md`, which credits [J. Dempsey, L. van Iersel,
M. Jones, Y. Murakami and N. Zeh, *A wild sheep chase through an orchard* (Section 2, Theorem
2.1)][dempseyWildSheepChaseArxiv] (not read; unverified); [published as *Journal of Computer and
System Sciences* 165 (2027), 103879][dempsey2027wild] (not read; unverified). -/
def IsOrchardOrientation [Fintype V] (U : UNetworkData V X) (hU : IsUndirectedBinaryNetwork U)
    (N : NetworkData (V ⊕ Fin 2) X) : Prop :=
  IsOrientation U hU N ∧ IsBinary N ∧ IsOrchard N

end Domains.Biology.Phylogenetics.UndirectedOrchards
