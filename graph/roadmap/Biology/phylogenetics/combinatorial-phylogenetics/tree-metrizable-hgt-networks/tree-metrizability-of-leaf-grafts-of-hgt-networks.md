# Tree-metrizability of leaf-grafts of HGT networks

HGT networks, trees on a set of taxa and tree-metrizable networks are defined in [Tree-metrizable network with horizontal gene transfer](tree-metrizable-hgt-networks-with-many-reticulations.md).

Let $N$ be an HGT network on a set $X$ of taxa, let $\ell\in X$, and let $T$ be a tree on a set $Y$ of taxa. A *leaf-graft* of $T$ onto $N$ at $\ell$ is an HGT network $N'$ on the disjoint union $(X\setminus\{\ell\})\sqcup Y$ that is obtained from disjoint copies of $N$ and $T$ by identifying the root of $T$ with the leaf $\ell$ of $N$. Its transfer arcs are the transfer arcs of $N$, and each taxon labels the leaf that it labels in $N$ or in $T$.

**Theorem.** The network $N'$ is tree-metrizable if and only if $N$ is tree-metrizable.

## Remarks

For a tree-metrizable network $N$, a tree $T$ and a leaf $\ell$ of $N$, the leaf-graft $N\#_\ell T$ (root of $T$ identified with $\ell$) is tree-metrizable iff $N$ is. Here *tree-metrizable* is meant in a wider sense: for some admissible arc lengths and probabilities the distance on the network is a [tree metric](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric.md), where the tree may have vertices of any degree. The grafted tree $T$ is binary, as above. This is derived here: leaf-grafting a tree onto a leaf adds the same pendant lengths to all distances involving that leaf, that is, for a leaf $y$ of $T$ and another taxon $z$ of $N$, the distance between $z$ and $y$ is the old one between $z$ and $\ell$ plus the length of the path from the root of $T$ to $y$; the distances within $N$ and within $T$ stay. So the [four-point conditions](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric-iff-four-point-condition.md) on new quartets reduce to old ones, to those of $T$ and to the triangle inequality.

The source states the theorem for a tree-metrizable $N$. That $N$ is tree-metrizable when $N'$ is, is derived here.

## Sources

- M. Hendriksen, A. Francis, "Tree-metrizable HGT networks", arXiv:1908.08647 (2019), Definition 4.1 and Theorem 4.3, <https://doi.org/10.48550/arXiv.1908.08647>.
