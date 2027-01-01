# Metrizability of caterpillar networks on their displayed trees

HGT networks, trees, choices of parents and $T$-metrizable networks are defined in [Tree-metrizable network with horizontal gene transfer](tree-metrizable-hgt-networks-with-many-reticulations.md), and caterpillar networks in [Non-trivial transfer arcs of caterpillar networks](non-trivial-transfer-arcs-of-caterpillar-networks.md).

Let $n \gt 3$, let $C$ be a caterpillar network on the taxa $x_1,\dots,x_n$, and let $T$ be a tree on these taxa. The network $C$ *displays* $T$ when, for some choice of parents $K$ of $C$, the nonempty sets of taxa whose leaves can be reached from a vertex of $C$ along arcs in $K$ are exactly the sets of taxa below the vertices of $T$.

**Theorem.** If $C$ displays $T$, then $C$ is $T$-metrizable.

## Remarks

In a caterpillar network every transfer ends on the pendant arc of $x_n$, so each displayed tree only moves $x_n$ along the caterpillar spine; with suitable probabilities the averaged position of $x_n$ realizes any of the displayed trees. Here the averaged position is a point of the pendant arc on which $x_n$ stands in the displayed tree, in general not the end of the transfer arc there; the arc lengths of the network may be any positive numbers. So the averaged distances are path lengths in that tree for some positive arc lengths. The reason is derived here: when the other places of $x_n$ have small probabilities in suitable proportions, the averaged distances from $x_n$ are those from one such point.

The result also holds when $x_1,\dots,x_{n-2}$ stand in another order along the spine, with the same list of transfer arcs, as long as the pendant arcs of $x_{n-1}$ and $x_n$ have a common end once the root is suppressed. This is derived here.

## Sources

- M. Hendriksen, A. Francis, "Tree-metrizable HGT networks", arXiv:1908.08647 (2019), Section 2.2, Definition 5.2 and Theorem 5.4, <https://doi.org/10.48550/arXiv.1908.08647>.
