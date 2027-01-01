# Minimum-weight T-joins via minimum-weight perfect matchings

Let $G = (V, E)$ be a finite connected undirected graph without loops, parallel edges allowed, with nonnegative edge lengths $w : E \to \mathbb{R}_{\ge 0}$, and let $T \subseteq V$ with $|T|$ even. Let $K_T$ be the complete graph on $T$ with edge weights $d_w(u, v)$ equal to the shortest-path distance in $(G, w)$.

1. The minimum weight of a [$T$-join](../../../ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/t-join-dominant.md) $J \subseteq E$ in $(G, w)$ equals the minimum weight of a perfect matching in $(K_T, d_w)$.
2. Take any minimum-weight perfect matching in $(K_T, d_w)$ and, for each of its pairs, any shortest path without repeated vertices. The symmetric difference of these paths, the set of edges that lie on an odd number of them, is a $T$-join of minimum weight. The paths have together at most $\frac{|T|}{2}(|V| - 1)$ edges, counted with repetition.

## Remarks

The source's claims beyond the statement above. Taking the symmetric difference of the shortest paths that correspond to an optimal matching recovers an optimal $T$-join in polynomial time.

## Proof sketch

For any perfect matching on $K_T$, the symmetric difference of shortest paths for its pairs is a $T$-join of weight at most the matching weight (since $w \ge 0$ and dropping repeated edges only lowers weight). Conversely, every $T$-join $J \subseteq E$ is the union of $|T|/2$ edge-disjoint paths that pair the vertices of $T$ and of edge-disjoint cycles: taking away paths as in the proof for [inclusion-minimal $T$-joins](minimal-t-joins-as-edge-disjoint-paths.md), where there are no cycles, leaves a set of edges in which all degrees are even. The cycles have nonnegative weight, and each path is at least as long as the distance of its endpoints, so the pairs form a perfect matching of weight at most $w(J)$. Hence the two minima agree, and the symmetric difference for an optimal matching is an optimal $T$-join. A path without repeated vertices has at most $|V| - 1$ edges.

Multisets of edges give the same minimum: deleting pairs of copies of the same edge leaves a $T$-join of no larger weight.

## Sources

- J. Edmonds and E. L. Johnson, "Matching, Euler tours and the Chinese postman", *Mathematical Programming* 5 (1973), 88–124, §2–3, <https://doi.org/10.1007/BF01580113>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §29.1 and §29.5, <https://link.springer.com/book/9783540443896>
