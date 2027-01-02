# Chinese postman problem via minimum-weight T-joins

In a connected undirected graph with nonnegative edge lengths, the minimum length of a closed walk traversing every edge at least once equals the total edge weight plus the minimum weight of an $\operatorname{Odd}(G)$-join.

Let $G = (V, E)$ be a finite connected undirected graph without loops, parallel edges allowed, with nonnegative edge lengths $w : E \to \mathbb{R}_{\ge 0}$, and let $T = \operatorname{Odd}(G) = \{ v \in V : \deg_G(v) \text{ is odd} \}$. A [$T$-join](../../../../ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/t-join-dominant.md) is a multiset of edges whose odd-degree vertices are exactly $T$.

(**Reduction to minimum-weight $T$-join**) For given $m_e \in \mathbb{Z}_{\ge 0}$, a closed walk traversing every edge $e \in E$ exactly $1 + m_e$ times exists if and only if the multiset of extra copies, $m_e$ of each edge $e$, makes every vertex degree even, that is, if and only if it is a $T$-join. An optimal multiplicity vector can be chosen to satisfy $m_e \in \{0, 1\}$ and corresponds to a $T$-join $J \subseteq E$, which has the minimum weight among all $T$-joins, multisets included. Consequently,

$$
\min \{ w(W) : W \text{ a closed walk covering } E \} = w(E) + \min \{ w(J) : J \text{ a } T\text{-join in } G \}.
$$

## Remarks

The source's claims beyond the statement above. Finding a minimum-weight $T$-join [reduces to a minimum-weight perfect matching](../minimum-weight-t-joins-via-perfect-matchings.md) on the odd-degree vertices, with shortest-path distances as weights. Inclusion-minimal $T$-joins are [unions of edge-disjoint paths pairing the vertices of $T$](../minimal-t-joins-as-edge-disjoint-paths.md).

## Proof idea

A closed walk enters and leaves each vertex equally often, so the multiset of its edges has even degree at every vertex. Conversely, [Euler's theorem for connected multigraphs](../../../paths-cycles-connectivity/eulerian-circuits/exists-indexed-eulerian.md) gives a closed walk that uses each copy of each edge exactly once, if all degrees are even; the multigraph is connected, since it contains every edge of $G$. The degrees with the extra copies are all even exactly when the extra copies form a $T$-join.

In particular, adding a second copy of each edge in a $T$-join $J \subseteq E$ gives a closed walk of length $w(E) + w(J)$. The set $E$ itself is a $T$-join, so there are $T$-joins. From any $T$-join, deleting pairs of copies of the same edge preserves the parity of all degrees and does not increase the weight (since $w \ge 0$), and leaves a $T$-join $J \subseteq E$. So the minimum over all closed covering walks is attained with $m_e \in \{0, 1\}$.

## Sources

- J. Edmonds and E. L. Johnson, "Matching, Euler tours and the Chinese postman", *Mathematical Programming* 5 (1973), 88–124, §2–3, <https://doi.org/10.1007/BF01580113>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §29.1 and §29.5, <https://link.springer.com/book/9783540443896>
