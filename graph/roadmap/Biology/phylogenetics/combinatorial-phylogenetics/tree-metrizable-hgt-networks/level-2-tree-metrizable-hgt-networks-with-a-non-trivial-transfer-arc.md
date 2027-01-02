# Level-2 tree-metrizable HGT networks with a non-trivial transfer arc

HGT networks, trees, tree-metrizable networks and $T$-metrizable networks are defined in [Tree-metrizable network with horizontal gene transfer](tree-metrizable-hgt-networks-with-many-reticulations.md), and non-trivial transfer arcs in [Non-trivial transfer arcs of caterpillar networks](non-trivial-transfer-arcs-of-caterpillar-networks.md).

A *biconnected component* of an HGT network $N$ is a maximal connected subgraph of the undirected graph of $N$ that stays connected after the removal of any one of its arcs. The network $N$ is *level-2* when each of its biconnected components contains at most two transfer arcs.

**Theorem.** For every $n\ge4$ there is a level-2 HGT network $N$ on $n$ taxa that has a non-trivial transfer arc, is tree-metrizable, and is $T$-metrizable for some tree $T$ that differs from the underlying tree of $N$ as an unrooted tree. That is, the sets of taxa below the vertices of $T$ and their complements are not the same family as the nonempty sets of taxa below the vertices of $N$ along tree arcs and their complements.

See [Minimal support networks of level-2 tree-metrizable HGT networks](minimal-support-networks-of-level-2-tree-metrizable-hgt-networks.md) for a restriction on the minimal support networks of these components.

## Remarks

The source's claims beyond the statement above. Definition 6.3 of the source words biconnected components with HGT-connectedness in place of connectedness, both for the component and for what is left when one arc is taken away. Ordinary connectedness is meant: the source remarks that a graph falls apart when a leaf arc is removed, and its Definition 6.1 explains HGT-connectedness for two arcs only.

For $n\gt4$ networks as in the theorem can be obtained as leaf-grafts of caterpillar networks on four taxa; see [Metrizability of caterpillar networks on their displayed trees](metrizability-of-caterpillar-networks-on-their-displayed-trees.md) and [Tree-metrizability of leaf-grafts of HGT networks](tree-metrizability-of-leaf-grafts-of-hgt-networks.md). Hence non-trivial level-$2$ tree-metrizable networks exist on $n$ leaves for all $n\ge4$, including networks that are $T$-metrizable for a tree $T$ other than their underlying tree.

## Sources

- M. Hendriksen, A. Francis, "Tree-metrizable HGT networks", arXiv:1908.08647 (2019), Corollary 4.4 and Definitions 6.1 and 6.3, <https://doi.org/10.48550/arXiv.1908.08647>.
