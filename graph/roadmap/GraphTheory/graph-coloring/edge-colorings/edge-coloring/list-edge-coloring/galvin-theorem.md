# Galvin's list edge coloring theorem

For every finite bipartite loopless [multigraph](../../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md) $M$, with parallel edges allowed, the [list chromatic index](../exists-list-chromatic-index.md), the [chromatic index](../multigraph-chromatic-index.md) and the [maximum degree](../../../../paths-cycles-connectivity/eulerian-circuits/max-degree.md) agree:

$$
\chi'_\ell(M)=\chi'(M)=\Delta(M).
$$

In particular, each edge may have its own list of $\Delta(M)$ colors: for every such choice of lists, which need not agree, even for parallel edges, there is a proper edge coloring that gives each edge a color from its list.

## Proof sketch

If there are no edges, all three numbers are zero. Otherwise, choose a bipartition. [König's edge coloring theorem](../k-nig-s-edge-coloring-theorem-for-bounde.md) gives an ordinary proper coloring with $\Delta(M)$ colors. Its Galvin orientation is [kernel-perfect](galvin-kernel-perfectness.md) and has [outdegree at most $\Delta(M)-1$](galvin-outdegrees.md), so the [kernel lemma](kernel-lemma.md) gives a coloring from arbitrary lists of size at least $\Delta(M)$. For the reverse bounds, [constant edge lists](constant-edge-lists.md) give $\chi'(M)\leq\chi'_\ell(M)$, and the edges at a vertex of maximum degree need $\Delta(M)$ distinct colors.

## Sources

- F. Galvin, [The list chromatic index of a bipartite multigraph](https://doi.org/10.1006/jctb.1995.1011), *Journal of Combinatorial Theory, Series B* 63 (1995), 153–158, abstract (the three-way equality).
- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §1, pp. 1–2 (inequalities and Lemma 1), and §2, p. 3 (the bipartite proof).
