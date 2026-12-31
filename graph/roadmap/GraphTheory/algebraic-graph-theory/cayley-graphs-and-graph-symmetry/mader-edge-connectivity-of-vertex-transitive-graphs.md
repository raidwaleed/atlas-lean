# Mader's theorem on the edge connectivity of vertex-transitive graphs

Let $\Gamma$ be a finite connected simple graph with at least two vertices that is [vertex-transitive](../part-02/is-vertex-transitive.md), and let $d$ be the common degree of its vertices. Then the [edge connectivity](../../paths-cycles-connectivity/connectivity-cuts-and-menger/cartesian-edge-connectivity/edge-cut-number.md) of $\Gamma$ is $d$: for every set $A$ of vertices that is neither empty nor the set of all vertices, at least $d$ edges join $A$ to its complement, and for some such $A$ exactly $d$ edges do.

## Expansion

A single vertex gives a set with exactly $d$ edges, so the edge connectivity $\lambda$ is at most $d$. Suppose that $\lambda < d$, and let $A$ be a smallest nonempty proper set of vertices with exactly $\lambda$ edges to its complement; it has at most half of the vertices. The number of edges that leave a set is a submodular function of the set, so two different images of $A$ under automorphisms are disjoint. Therefore an automorphism that sends one vertex of $A$ to another maps $A$ onto itself, and the graph induced on $A$ is regular, of some degree $r \le |A| - 1$. Hence $\lambda = |A|(d - r)$, where $d - r \ge 1$ because $\Gamma$ is connected. If $|A| \le d$, then $|A|(d - r) \ge |A|(d + 1 - |A|) \ge d$; if $|A| > d$, then $|A|(d - r) > d$. Both contradict $\lambda < d$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Godsil and Royle's book for the edge connectivity of connected vertex-transitive graphs, compare the statement with it and give the place.

## Depends on

- [Vertex-transitive graph](../part-02/is-vertex-transitive.md)
- [Edge connectivity of a finite graph](../../paths-cycles-connectivity/connectivity-cuts-and-menger/cartesian-edge-connectivity/edge-cut-number.md)

## Proof depends on

None.

## Sources

- C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer, 2001, [doi:10.1007/978-1-4613-0163-9](https://doi.org/10.1007/978-1-4613-0163-9) (not read; unverified).
- W. Mader, "Minimale n-fach kantenzusammenhängende Graphen", *Mathematische Annalen* 191 (1971), 21–28 (not read; unverified).
