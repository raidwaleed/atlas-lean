# Minimal support networks of level-2 tree-metrizable HGT networks

HGT networks and tree-metrizable networks are defined in [Tree-metrizable network with horizontal gene transfer](tree-metrizable-hgt-networks-with-many-reticulations.md), non-trivial transfer arcs in [Non-trivial transfer arcs of caterpillar networks](non-trivial-transfer-arcs-of-caterpillar-networks.md), and level-2 networks and biconnected components in [Level-2 tree-metrizable HGT networks with a non-trivial transfer arc](level-2-tree-metrizable-hgt-networks-with-a-non-trivial-transfer-arc.md).

*Minimal support networks.* Let $B$ be a biconnected component of an HGT network $N$. Call a vertex $v$ of $B$ *deficient* when fewer arcs of $B$ than arcs of $N$ start at $v$. A *minimal support network* of $B$ is an HGT network that is obtained from $B$ as follows: for each deficient vertex $v$, add one new leaf and a tree arc from $v$ to it, and label the new leaves bijectively by a set $Y$ of taxa. There has to be an injective map $\kappa$ from $Y$ to the taxa of $N$ such that the new leaf labelled $y$ hangs at a vertex from which the leaf of $\kappa(y)$ in $N$ can be reached along a directed path. The transfer arcs are those of $B$.

*Caterpillar underlying tree.* An HGT network has a *caterpillar underlying tree* when exactly one of the sets of taxa below its vertices along tree arcs has two elements.

**Theorem.** Let $N$ be a level-2 tree-metrizable HGT network, let $B$ be a biconnected component of $N$, and let $M$ be a minimal support network of $B$. Then at least one of the following holds:

- $B$ contains the root of $N$;
- $M$ has no non-trivial transfer arc;
- $M$ has a caterpillar underlying tree.

## Remarks

The source's claims beyond the statement above. Two minimal support networks of the same biconnected component differ only in the labels of the new leaves.

In a level-$2$ tree-metrizable network, any minimal support network of a biconnected component has a caterpillar underlying tree, unless it contains the root or all its reticulation arcs join adjacent arcs of the underlying tree. Here *tree-metrizable* is meant in a wider sense: for some admissible arc lengths and probabilities the distance on the network is a [tree metric](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric.md), where the tree may have vertices of any degree. In the two exceptions, the component contains the root of $N$, or all transfer arcs of the minimal support network are trivial. This wider statement is derived here. If none of the three cases of the theorem holds, the [four-point condition](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric-iff-four-point-condition.md) fails for some four taxa of $N$, whatever the admissible arc lengths and probabilities.

## Sources

- M. Hendriksen, A. Francis, "Tree-metrizable HGT networks", arXiv:1908.08647 (2019), Definition 6.4 and Theorem 6.5, <https://doi.org/10.48550/arXiv.1908.08647>.
