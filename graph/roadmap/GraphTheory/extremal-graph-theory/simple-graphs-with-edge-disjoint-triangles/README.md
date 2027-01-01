# Simple graphs with edge-disjoint triangles

In a simple graph, a triangle is a three-element set of pairwise adjacent vertices. The graph has edge-disjoint triangles if the intersection of any two distinct triangles has at most one vertex. Equivalently, no edge lies in two different triangles. The condition holds vacuously when the graph has fewer than two triangles; it does not require every edge to belong to a triangle.

## Idea

Triangles may meet at a vertex without violating the condition. Requiring every edge to be in a triangle as well gives the stronger property of local linearity; merely requiring distinct triangles to have different vertex sets would be much weaker.

## Statements

- [Distinct triangles share at most one vertex](distinct-triangles-share-at-most-one-vertex.md)

## In Mathlib

- [`SimpleGraph.TripartiteFromTriangles.locallyLinear`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Combinatorics/SimpleGraph/Triangle/Tripartite.lean#L256 "SimpleGraph.TripartiteFromTriangles.locallyLinear") shows that the tripartite graph built from a finite family of triples is locally linear, hence has edge-disjoint triangles, if its explicit triangles are edge-disjoint and there are no accidental triangles.
