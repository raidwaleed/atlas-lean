# Strict surplus of the Gallai–Edmonds set A(G)

Let $G = (V, E)$ be a finite simple graph with [Gallai-Edmonds partition](gallai-edmonds-structure-and-blossoms/gallai-edmonds-partition.md) $D = D(G)$, $A = A(G)$, $C = C(G)$. For every nonempty $S \subseteq A$, the neighbours of $S$ meet at least $|S| + 1$ components of $G[D]$.

## Proof sketch

Choose $a \in S$, a neighbour $d \in D$ of $a$ and a maximum matching $M$ that misses $d$. By the [Gallai-Edmonds structure theorem](gallai-edmonds-structure-and-blossoms/gallai-edmonds-structure-theorem.md), $M$ matches the vertices of $S$ into $|S|$ distinct components of $G[D]$, and none of these has a vertex that $M$ misses. So the component of $d$ is a further one. Each of the $|S| + 1$ components contains a neighbour of a vertex of $S$.

## Sources

- L. Lovasz, M. D. Plummer, "Matching Theory", Annals of Discrete Mathematics 29, North-Holland (1986), Theorem 3.2.1.
- D. B. West, "A short proof of the Berge-Tutte Formula and the Gallai-Edmonds Structure Theorem", European Journal of Combinatorics 32 (2011).
