# Minimal T-joins are unions of edge-disjoint paths pairing the vertices of T

Let $G = (V, E)$ be a finite undirected graph without loops, parallel edges allowed, and let $T \subseteq V$. Let $J \subseteq E$ be a [$T$-join](../../../ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/t-join-dominant.md), a set of edges whose odd-degree vertices are exactly $T$, that is minimal for inclusion: no proper subset of $J$ is a $T$-join. Then $|T|$ is even, and $J$ is the union of $|T|/2$ edge-disjoint paths without repeated vertices that pair the vertices of $T$, that is, each vertex of $T$ is an endpoint of exactly one path, and every endpoint lies in $T$.

## Proof sketch

Let $s \in T$. The component of $s$ in $(V, J)$ has an [even number of vertices of odd degree](../../paths-cycles-connectivity/eulerian-circuits/even-sum-degree.md), so it contains some $t \in T$ with $t \ne s$. Take a path $P \subseteq J$ from $s$ to $t$ without repeated vertices. Then $J \setminus P$ is a $(T \setminus \{s, t\})$-join. Repeating this gives $|T|/2$ edge-disjoint paths in $J$ that pair the vertices of $T$. Their union $K \subseteq J$ is a $T$-join, since each vertex of $T$ is an endpoint exactly once and the inner vertices of a path have degree two in it. By minimality, $K = J$.

## Sources

- J. Edmonds and E. L. Johnson, "Matching, Euler tours and the Chinese postman", *Mathematical Programming* 5 (1973), 88–124, §2–3, <https://doi.org/10.1007/BF01580113>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §29.1 and §29.5, <https://link.springer.com/book/9783540443896>
