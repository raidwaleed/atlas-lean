# Non-trivial transfer arcs of caterpillar networks

HGT networks and their transfer arcs and tree arcs are defined in [Tree-metrizable network with horizontal gene transfer](tree-metrizable-hgt-networks-with-many-reticulations.md).

*Underlying tree.* A taxon lies *below* a vertex $v$ of an HGT network $N$ when a path of tree arcs, possibly of length zero, leads from $v$ to the leaf of this taxon. The *underlying tree* of $N$ is the rooted tree formed by the tree arcs of $N$, after suppression of every vertex other than the root at which exactly one tree arc starts. The two ends of a transfer arc then lie on arcs of the underlying tree.

*Non-trivial transfer arcs.* Suppress also the root of the underlying tree, so that its two arcs become one arc. A transfer arc is *non-trivial* when its two ends lie on two different arcs of the resulting unrooted tree that have no end vertex in common.

*Caterpillar networks.* Let $n \gt 3$. An HGT network on the taxa $x_1,\dots,x_n$ is a *caterpillar network* when

- the sets of taxa below its vertices are the sets $\{x_i\}$ for $1\le i\le n$ and the sets $\{x_1,\dots,x_k\}$ for $2\le k\le n$;
- its transfer arcs are $n-2$ distinct arcs $a_1,\dots,a_{n-2}$, where only the taxon $x_i$ lies below the tail of $a_i$ and only the taxon $x_n$ lies below the head of $a_i$;
- for $i \lt j$, a path of tree arcs leads from the head of $a_j$ to the head of $a_i$.

**Theorem.** A caterpillar network on $n \gt 3$ taxa has exactly $n-2$ non-trivial transfer arcs.

See [Metrizability of caterpillar networks on their displayed trees](metrizability-of-caterpillar-networks-on-their-displayed-trees.md) for the theorem that a caterpillar network is metrizable on every tree that it displays.

## Remarks

The count also holds when the leaves stand in another order along the spine, with exactly the same transfer arcs, as long as the pendant arc of $x_n$ has no common end with any of the pendant arcs of $x_1,\dots,x_{n-2}$ once the root is suppressed: each of the $n-2$ transfer arcs then joins two arcs without a common end. This is derived here.

## Sources

- M. Hendriksen, A. Francis, "Tree-metrizable HGT networks", arXiv:1908.08647 (2019), Definitions 2.7 and 5.2 and Section 5, <https://doi.org/10.48550/arXiv.1908.08647>.
