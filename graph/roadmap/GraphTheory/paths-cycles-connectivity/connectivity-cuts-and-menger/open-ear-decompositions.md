# Open ear decompositions of finite simple graphs

Let $G$ be a finite simple graph. An *open ear* of a subgraph $H$ of $G$ is a path in $G$ with at least one edge whose two ends are distinct vertices of $H$ and which has no other vertex and no edge in common with $H$. An *open ear decomposition* of $G$ is a sequence of subgraphs $G_0, G_1, \dots, G_m$ of $G$ with $m \ge 0$ such that

- $G_0$ is a cycle, with at least three vertices,
- for $0 \le i < m$ the graph $G_{i+1}$ is the union of $G_i$ and an open ear of $G_i$, and
- $G_m = G$.

Then $G$ has an open ear decomposition if and only if $G$ is [2-vertex-connected](vertex-connectivity/is-vertex-connected.md), that is, $G$ has at least three vertices, it is connected, and it stays connected after the deletion of any one vertex.

## Expansion

A cycle is 2-vertex-connected, and this property is kept when an open ear is added: after the deletion of a vertex, each remaining vertex of the ear is still joined, along the ear, to at least one end of the ear that is left. Conversely, let $G$ be 2-vertex-connected. It contains a cycle. Among the subgraphs of $G$ that have an open ear decomposition let $H$ be one with the largest number of edges. An edge of $G$ that joins two vertices of $H$ belongs to $H$, as otherwise it would be an open ear of $H$, against the choice of $H$. If $H$ did not contain all vertices, there would be an edge from a vertex $u$ of $H$ to a vertex $v$ outside $H$. As $G$ without $u$ is connected, it contains a path from $v$ to a vertex of $H$; cut it at its first vertex in $H$. Together with the edge from $u$ to $v$ this is an open ear of $H$, which contradicts the choice of $H$. So $H = G$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Whitney's article and in Diestel's book for the construction of 2-connected graphs from a cycle by adding paths, compare the statement with them, in particular whether parallel edges are allowed, and give the places.

## Depends on

- [$k$-vertex-connected graph](vertex-connectivity/is-vertex-connected.md)

## Proof depends on

- [Characterization of 2-vertex-connected graphs](vertex-connectivity/is-vertex-connected-two-iff.md)
- [Cycles through each vertex of a 2-vertex-connected graph](vertex-connectivity/exists-cycle-through.md)
- [An edge leaves every nonempty proper vertex set of a preconnected graph](../reachability-and-connectedness/exists-adj-of-mem-of-not-mem.md)

## Sources

- H. Whitney, “Non-separable and planar graphs”, *Transactions of the American Mathematical Society* 34 (1932), 339–362 (not read; unverified).
- R. Diestel, *Graph Theory*, Springer (not read; unverified).
