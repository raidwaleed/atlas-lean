# Blind–Mani theorem on the graphs of simple polytopes

A nonempty convex polytope of dimension $d$ is called simple if each of its vertices lies on exactly $d$ edges. Let $P$ and $Q$ be simple polytopes and let $\varphi$ be an isomorphism from the [graph of $P$](../faces-of-convex-polytopes/graph.md) to the graph of $Q$. Then a set $S$ of vertices of $P$ is the set of all vertices of a [face](../faces-of-convex-polytopes/faces.md) of $P$ if and only if $\varphi(S)$ is the set of all vertices of a face of $Q$. In particular, there is exactly one isomorphism from the [face lattice](../faces-of-convex-polytopes/face-lattice.md) of $P$ to the face lattice of $Q$ that agrees with $\varphi$ on the vertices.

## Expansion

This is the argument of Kalai. For an acyclic orientation $O$ of the graph let $f(O)$ be the sum of $2^{\operatorname{indeg}(v)}$ over all vertices $v$. In a simple polytope any $k$ edges at a vertex are the edges at this vertex of exactly one face of dimension $k$. So $f(O)$ counts the pairs of a nonempty face and a sink of its graph. Each nonempty face has at least one sink. So $f(O)$ is at least the number of nonempty faces, with equality exactly if each of them has only one sink. A linear functional with different values at the vertices gives an orientation of this kind. So the acyclic orientations for which each nonempty face has only one sink are the acyclic orientations with the smallest value of $f$, and the graph determines them. The empty set belongs to the empty face. For $k \ge 0$ a nonempty set $S$ of vertices is the vertex set of a face of dimension $k$ if and only if the graph induced on $S$ is connected and regular of degree $k$ and, for some orientation of this kind, no edge is directed from a vertex outside $S$ to a vertex in $S$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the articles of Blind and Mani-Levitska and of Kalai for the theorem that the graph of a simple polytope determines the polytope up to combinatorial equivalence, compare the statement with it and give the places.

## Depends on

- [The graph of a polytope](../faces-of-convex-polytopes/graph.md)
- [Faces of a convex polytope](../faces-of-convex-polytopes/faces.md)
- [Face lattice of a polytope](../faces-of-convex-polytopes/face-lattice.md)
- [Dimension of a polytope](../faces-of-convex-polytopes/dim.md)

## Proof depends on

- [Balinski's theorem](../faces-of-convex-polytopes/balinski.md)
- [A face of a face of a polytope is a face of the polytope](../faces-of-convex-polytopes/mem-faces-of-is-exposed.md)

## Sources

- R. Blind and P. Mani-Levitska, Puzzles and polytope isomorphisms, *Aequationes Mathematicae* 34 (1987), 287–297 (not read; unverified).
- G. Kalai, A simple way to tell a simple polytope from its graph, *Journal of Combinatorial Theory, Series A* 49 (1988), 381–383 (not read; unverified).
