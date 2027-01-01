# Subgraphs of multigraphs

For graphs using the same ambient vertex and edge types, $H$ is a subgraph of $G$ if every vertex of $H$ is a vertex of $G$ and every incidence of an edge with a pair of endpoints in $H$ also holds in $G$.

## Idea

Checking edges alone could miss an isolated vertex. The incidence condition and the vertex condition account for these two different parts of a graph.

## Statements

- [Containment of vertices and incidences](containment-of-vertices-and-incidences.md) (`Graph.IsSubgraph`)

## In Mathlib

- [Incidences shared by two graphs in their meet (`Graph.inf_isLink`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Combinatorics/Graph/Lattice.lean#L72 "Graph.inf_isLink").
