# The Chvátal–Erdős theorem on Hamiltonian cycles

Let $G$ be a finite simple graph with at least three vertices. Let $\kappa(G)$ be the largest integer $k \ge 0$ for which $G$ is [$k$-vertex-connected](../connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md), that is, for which $G$ has more than $k$ vertices and remains connected whenever fewer than $k$ vertices are removed. Let $\alpha(G)$ be the largest number of pairwise nonadjacent vertices of $G$.

If $\alpha(G) \le \kappa(G)$, then $G$ is Hamiltonian, that is, it has a cycle that visits every vertex exactly once.

## Expansion

Put $k = \kappa(G)$; then $k \ge \alpha(G) \ge 1$. If $k = 1$, any two vertices are adjacent, and the claim is clear. Let $k \ge 2$. Every vertex has at least $k$ neighbours, so $G$ has a cycle with at least $k + 1$ vertices, as one sees at an end of a longest path. Let $C$ be a longest cycle with one of its two directions, and suppose that a vertex $v$ is not on $C$. Add a vertex $u$ whose neighbours are exactly the vertices of $C$. If fewer than $k$ vertices other than $u$ and $v$ are removed, the rest of $G$ is connected and contains a vertex of $C$, so $v$ and $u$ are not separated. By Menger's theorem there are $k$ paths from $v$ to $u$ that have only their ends in common. Stop each of them at its first vertex $c_i$ on $C$. This gives $k$ paths from $v$ to vertices $c_1, \dots, c_k$ of $C$ that have only $v$ in common and meet $C$ only in their last vertices. Let $c_i^+$ be the vertex after $c_i$ on $C$. If $c_i^+$ were one of the vertices $c_j$ or adjacent to $v$, one could replace the edge $c_i c_i^+$ of $C$ by a path through $v$ and get a longer cycle. If $c_i^+$ and $c_j^+$ were adjacent for some $i \ne j$, one would get a longer cycle from $C$ by deleting the edges $c_i c_i^+$ and $c_j c_j^+$ and adding the edge $c_i^+ c_j^+$ and the two paths from $v$ to $c_i$ and to $c_j$. So $v, c_1^+, \dots, c_k^+$ are $k + 1$ pairwise nonadjacent vertices, which contradicts $\alpha(G) \le k$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chvátal and Erdős for the theorem on Hamiltonian circuits, compare the definition of the connectivity, in particular for complete graphs, and the statement with it and give the place.

## Depends on

- [$k$-vertex-connected graph](../connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md)

## Proof depends on

- [Menger's theorem, vertex form](../connectivity-cuts-and-menger/menger-s-theorem/menger-vertex.md)

## Related topics

- [Dirac's theorem](dirac.md)
- [Ore's theorem](ore.md)

## Sources

- V. Chvátal and P. Erdős, "A note on Hamiltonian circuits", *Discrete Mathematics* 2 (1972), 111–113 (not read; unverified).
