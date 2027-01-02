# Subdivisions of complete graphs in the graphs of polytopes

Let $d \ge 1$ and let $P$ be a convex polytope of [dimension](../faces-of-convex-polytopes/dim.md) $d$. Then the [graph of $P$](../faces-of-convex-polytopes/graph.md) contains a subdivision of the complete graph on $d + 1$ vertices. That is, there are $d + 1$ distinct vertices of $P$ and, for each pair of them, a path in the graph of $P$ that joins the two vertices of the pair, such that no path contains one of the $d + 1$ vertices in its interior and any two of the paths have no vertex in common except common ends.

## Expansion

The proof is by induction on $d$. A polytope of dimension $1$ is a segment, and its graph is the complete graph on two vertices. Let $d \ge 2$, let $v$ be a vertex of $P$, and cut $P$ by a hyperplane that separates $v$ from the other vertices. The section $Q$ is a polytope of dimension $d - 1$. Its vertices are the points in which the hyperplane meets the edges of $P$ at $v$, and its edges are its intersections with the two-dimensional faces of $P$ at $v$. Replace a vertex of $Q$ on the edge $[v, w]$ by $w$, and an edge of $Q$ in the two-dimensional face $F$ by the path on the boundary of $F$ that avoids $v$ and joins the two neighbours of $v$ in $F$. Two different two-dimensional faces at $v$ meet only in $v$ or in an edge at $v$. So a subdivision of the complete graph on $d$ vertices in the graph of $Q$ becomes one in the graph of $P$ that avoids $v$, and $v$ with its edges to the $d$ chosen vertices completes it. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Grünbaum's book for the theorem on refinements of the complete graph in the graph of a polytope, compare the statement with it and give the place.

## Depends on

- [The graph of a polytope](../faces-of-convex-polytopes/graph.md)
- [Dimension of a polytope](../faces-of-convex-polytopes/dim.md)

## Proof depends on

- [Faces of a convex polytope](../faces-of-convex-polytopes/faces.md)
- [Intersections of faces are faces](../faces-of-convex-polytopes/inter-s-inter-mem-faces.md)

## Related topics

- [Balinski's theorem](../faces-of-convex-polytopes/balinski.md)

## Sources

- B. Grünbaum, *Convex Polytopes*, 2nd ed., Graduate Texts in Mathematics 221, Springer, 2003 (not read; unverified).
- B. Grünbaum, On the facial structure of convex polytopes, *Bulletin of the American Mathematical Society* 71 (1965), 559–560 (not read; unverified).
