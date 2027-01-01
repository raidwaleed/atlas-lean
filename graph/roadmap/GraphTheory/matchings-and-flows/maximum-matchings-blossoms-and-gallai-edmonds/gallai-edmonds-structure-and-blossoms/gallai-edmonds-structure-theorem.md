# Gallai-Edmonds structure theorem for maximum matchings

Let $G = (V, E)$ be a finite simple graph with [Gallai-Edmonds partition](gallai-edmonds-partition.md) $D = D(G)$, $A = A(G)$, $C = C(G)$. Then:

1. every component of $G[D]$ is [factor-critical](factor-critical-graphs.md);
2. $G[C]$ has a perfect matching;
3. every maximum matching of $G$ consists of a near-perfect matching of each component of $G[D]$, which misses exactly one vertex of the component, a perfect matching of $G[C]$, and $|A|$ edges matching $A$ into distinct components of $G[D]$. The components of $G[D]$ that none of these $|A|$ edges meets are exactly those with a vertex that the maximum matching misses, and each of them has exactly one such vertex.

## Remarks

The source's claims beyond the statement above. For every nonempty $S \subseteq A$, the neighbours of $S$ meet [at least $|S| + 1$ components of $G[D]$](../strict-surplus-of-the-gallai-edmonds-set-a.md). The set $X = A$ [attains the minimum in the Tutte-Berge formula](../gallai-edmonds-set-a-attains-the-tutte-berge-minimum.md).

## Proof sketch

The stability lemma shows that deleting a vertex $a \in A$ lowers the [matching number](../endpoint-deletion-in-matchings/matching-num.md) $\nu$ by exactly one and leaves $D$ unchanged, $A$ replaced by $A \setminus \{a\}$ and $C$ unchanged; deleting all of $A$ therefore leaves a graph $G - A$ in which every vertex of $D$ is inessential, that is, missed by some maximum matching. Each component of $G[D]$ is then a connected graph without essential vertices, hence factor-critical by [Gallai's lemma](gallai-lemma-factor-critical.md), and $G[C]$ is matched perfectly because its vertices are covered by every maximum matching of $G - A$ and have no neighbours in $D$.

Let $k$ be the number of components of $G[D]$. A maximum matching of $G - A$ misses $k$ vertices and has $\nu(G) - |A|$ edges, so $|V| - 2\nu(G) = k - |A|$, and $X = A$ attains equality in the [odd-component bound](odd-components-bound-matching-number.md). In a maximum matching of $G$, each of the $k$ odd components of $G[D]$ has a vertex that is missed or matched into $A$. As only $k - |A|$ vertices are missed, the vertices of $A$ are matched into distinct components of $G[D]$, each other component of $G[D]$ has exactly one missed vertex, and no further vertex is missed. This is the shape (3).

## Sources

- T. Gallai, "Neuer Beweis eines Tutte'schen Satzes", Magyar Tud. Akad. Mat. Kutato Int. Kozl. 8 (1963).
- J. Edmonds, "Paths, trees, and flowers", Canadian Journal of Mathematics 17 (1965).
- L. Lovasz, M. D. Plummer, "Matching Theory", Annals of Discrete Mathematics 29, North-Holland (1986).
- D. B. West, "A short proof of the Berge-Tutte Formula and the Gallai-Edmonds Structure Theorem", European Journal of Combinatorics 32 (2011).
