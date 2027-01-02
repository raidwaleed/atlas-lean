# The Kou-Markowsky-Berman heuristic for Steiner tree in graphs

Let $G$ be a finite connected simple graph with nonnegative real edge weights $w$, and let $R$ be a nonempty set of vertices of $G$, the terminals. The weight of a graph whose edges are edges of $G$ is the sum of $w$ over its edges. For vertices $a$ and $b$ let $d_G(a, b)$ be the [shortest-path distance](../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/weighted-distance/weighted-dist.md), the least weight of a walk from $a$ to $b$ in $G$, where the weight of a walk is the sum of $w$ over its edges, counted with multiplicity. The **metric completion** on $R$ is the complete graph on $R$ in which each edge $\{a, b\}$ has the weight $d_G(a, b)$.

The **Kou-Markowsky-Berman heuristic** takes a minimum spanning tree $T$ of the metric completion and, for each edge $\{a, b\}$ of $T$, a shortest path from $a$ to $b$ in $G$, that is, a path of weight $d_G(a, b)$. Its output is the graph $H$ on the vertices of $G$ whose edges are exactly the edges of these paths.

For every choice of $T$ and of the shortest paths, any two terminals are joined by a walk in $H$, and the weight of $H$ is at most twice the weight of every Steiner tree for $R$ in $G$, that is, of every tree $U$ on a set $W$ of vertices with $R \subseteq W$ whose edges are edges of $G$. In particular, it is at most twice the optimum Steiner tree weight. The weights $w$ need not satisfy the triangle inequality.

## Remarks

The source's claims beyond the statement above. For an edge-weighted connected graph $G$ with nonnegative weights and terminal set $R$, the resulting subgraph connects $R$ and has total weight at most twice the optimum Steiner tree weight in $G$, even though $G$'s weights need not satisfy the triangle inequality.

Here $G$ is finite. It may have parallel edges and loops: each edge between $x$ and $y$ has weight at least $d_G(x, y)$, and a path uses no loop. For $R = \emptyset$ the metric completion has no vertices, so it has no spanning tree; the heuristic is then taken to return the graph without edges, which has weight $0$. The declaration does not contain these cases.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The distances $d_G$ are nonnegative, symmetric, zero on the diagonal and satisfy the triangle inequality, so the metric bound applies to the costs $d_G$ on the vertices of $G$: the weight of $T$ in the metric completion is at most twice the sum of $d_G(x, y)$ over the edges $\{x, y\}$ of $U$. This sum is at most the weight of $U$, since $d_G(x, y) \le w(\{x, y\})$ for every edge $\{x, y\}$ of $G$. The weight of $H$ is at most the sum of the weights of the chosen paths, which is the weight of $T$ in the metric completion.

The proof uses [The terminal MST is a 2-approximation for metric Steiner tree](metric-steiner-tree-mst-two-approximation.md).

## Sources

- L. Kou, G. Markowsky and L. Berman, "A Fast Algorithm for Steiner Trees", Acta Informatica 15, 1981.
- D. P. Williamson and D. B. Shmoys, "The Design of Approximation Algorithms", Cambridge University Press, 2011.
