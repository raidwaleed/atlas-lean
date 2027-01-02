# Multigraphs with labelled edges

A graph on ambient vertex and edge types specifies vertex and edge sets and a relation saying that an edge links two vertices. The relation is symmetric in the endpoints, its endpoints belong to the vertex set, and each edge in the edge set has exactly one unordered pair of endpoints. Labels outside the edge set have no endpoints.

## Idea

Distinct labels can name parallel edges with the same ends. Repeating a vertex as both endpoints records a loop rather than an edge between distinct vertices.

## Statements

- [Incidence data for vertices and edges](incidence-data-for-vertices-and-edges.md) (`Graph`)

## In Mathlib

- [Excluding edges whose endpoints coincide (`Graph.Loopless`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Combinatorics/Graph/Simple.lean#L42 "Graph.Loopless").
