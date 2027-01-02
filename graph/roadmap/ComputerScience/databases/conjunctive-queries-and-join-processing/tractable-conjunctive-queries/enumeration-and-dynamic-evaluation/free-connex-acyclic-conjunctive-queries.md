# Free-connex acyclic conjunctive queries

Let $Q$ be a [conjunctive query](../../conjunctive-queries/query.md) with hypergraph $H(Q) = (V, E)$, whose vertices are the
variables of $Q$ and whose edges are the variable sets of its atoms, and let $\mathrm{free}(Q)$ be its set of free variables, the
variables of its head. A hypergraph is *acyclic* if it has a [join tree](../../join-processing/has-join-tree.md): a tree whose
nodes are its edges, in which every vertex shared by two edges belongs to every edge on the path between them. A tree has at least
one node, so a hypergraph without edges is not acyclic in this sense. $Q$ is *acyclic* if $H(Q)$ is acyclic, and *free-connex* if
both $H(Q)$ and the hypergraph $(V, E \cup \{\mathrm{free}(Q)\})$ are acyclic.

## Remarks

A *head-path* of $Q$ is a sequence of variables $(x, z_1, \dots, z_k, y)$ with $k \ge 1$, $x, y \in \mathrm{free}(Q)$,
$z_1, \dots, z_k \notin \mathrm{free}(Q)$, that is a chordless path in $H(Q)$: consecutive variables occur together in an atom and
non-consecutive ones do not. An acyclic conjunctive query has a head-path if and only if it is not free-connex. This is not part of
the formal statement.

## Sources

- N. Carmeli and M. Kröll, "Enumeration complexity of conjunctive queries with functional dependencies", *Proceedings of ICDT 2018*; arXiv:1712.07880 <https://arxiv.org/abs/1712.07880>, Section 2 (classes of conjunctive queries), crediting the head-path characterization to Bagan, Durand and Grandjean.
