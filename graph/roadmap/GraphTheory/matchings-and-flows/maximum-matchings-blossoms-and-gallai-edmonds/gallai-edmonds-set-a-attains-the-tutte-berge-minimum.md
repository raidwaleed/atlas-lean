# The Gallai–Edmonds set A(G) attains the Tutte–Berge minimum

Let $G = (V, E)$ be a finite simple graph with [Gallai-Edmonds partition](gallai-edmonds-structure-and-blossoms/gallai-edmonds-partition.md) $D = D(G)$, $A = A(G)$, $C = C(G)$, and let $k$ be the number of connected components of $G[D]$. Write $\nu(G)$ for the [matching number](endpoint-deletion-in-matchings/matching-num.md), $o(G - X)$ for the number of components of $G - X$ with an odd number of vertices, $\operatorname{def}_G(X) = o(G - X) - |X|$ for the [deficiency of a vertex set](gallai-edmonds-structure-and-blossoms/vertex-set-deficiency.md) $X \subseteq V$, and $\operatorname{def}(G)$ for the [Tutte deficiency](gallai-edmonds-structure-and-blossoms/tutte-deficiency.md), the maximum of these values.

Then $o(G - A) = k$, every maximum matching of $G$ misses exactly $k - |A|$ vertices, and

$$
\nu(G) = \tfrac{1}{2}\left(|V| - k + |A|\right), \qquad \operatorname{def}(G) = \operatorname{def}_G(A) = k - |A|.
$$

So $X = A$ attains the minimum in the [Tutte-Berge formula](gallai-edmonds-structure-and-blossoms/tutte-berge-min-max-formula.md): the value $\frac{1}{2}\left(|V| + |X| - o(G - X)\right)$ is $\nu(G)$ for $X = A$, and at least $\nu(G)$ for every $X \subseteq V$.

## Proof sketch

By the [Gallai-Edmonds structure theorem](gallai-edmonds-structure-and-blossoms/gallai-edmonds-structure-theorem.md), a maximum matching misses one vertex in each of the $k - |A|$ components of $G[D]$ that it does not match with $A$, and no other vertex. Hence $|V| - 2\nu(G) = k - |A|$.

All neighbours of $D$ outside $D$ lie in $A$, so the components of $G - A$ are those of $G[D]$ and those of $G[C]$. The first have an odd number of vertices, since they are factor-critical, and the second an even number, since $G[C]$ has a perfect matching. Hence $o(G - A) = k$.

For every $X \subseteq V$, every matching [misses at least $\operatorname{def}_G(X)$ vertices](gallai-edmonds-structure-and-blossoms/odd-components-bound-matching-number.md). For $X = A$ a maximum matching misses exactly this number, so $X = A$ gives the maximum of $\operatorname{def}_G(X)$ and the minimum in the formula.

## Sources

- T. Gallai, "Neuer Beweis eines Tutte'schen Satzes", Magyar Tud. Akad. Mat. Kutato Int. Kozl. 8 (1963).
- J. Edmonds, "Paths, trees, and flowers", Canadian Journal of Mathematics 17 (1965).
- L. Lovasz, M. D. Plummer, "Matching Theory", Annals of Discrete Mathematics 29, North-Holland (1986).
- D. B. West, "A short proof of the Berge-Tutte Formula and the Gallai-Edmonds Structure Theorem", European Journal of Combinatorics 32 (2011).
