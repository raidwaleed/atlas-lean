# HGT networks on four taxa that display all three quartets

HGT networks and choices of parents are defined in [Tree-metrizable network with horizontal gene transfer](tree-metrizable-hgt-networks-with-many-reticulations.md).

Let $N$ be an HGT network on four taxa $x_1,x_2,x_3,x_4$. For a set $K$ of arcs of $N$ and two taxa $x,y$ with $z,w$ the other two, say that $K$ has the *quartet* $xy|zw$ when there is a vertex $v$ of $N$ such that the taxa whose leaves can be reached from $v$ along arcs in $K$ are exactly $x$ and $y$ or exactly $z$ and $w$. The network *displays* a quartet when some choice of parents of $N$ has it.

Two taxa $x$ and $y$ are *HGT-connected* when some transfer arc of $N$ joins, in either direction, a vertex from which only the leaf of $x$ can be reached along tree arcs and a vertex from which only the leaf of $y$ can be reached along tree arcs.

**Theorem.** Suppose that the set of all tree arcs of $N$ has the quartet $x_1x_2|x_3x_4$. Then $N$ displays each of the quartets $x_1x_2|x_3x_4$, $x_1x_3|x_2x_4$ and $x_1x_4|x_2x_3$ if and only if at least one of the following holds:

- $x_1$ is HGT-connected to $x_3$ and to $x_4$;
- $x_2$ is HGT-connected to $x_3$ and to $x_4$;
- $x_3$ is HGT-connected to $x_1$ and to $x_2$;
- $x_4$ is HGT-connected to $x_1$ and to $x_2$.

## Remarks

The source's claims beyond the statement above. Two arcs $a_1$ and $a_2$ of the [underlying tree](non-trivial-transfer-arcs-of-caterpillar-networks.md) of an HGT network are called *HGT-connected*, written $a_1-a_2$, when a transfer arc joins a vertex that subdivides $a_1$ and a vertex that subdivides $a_2$, in either direction. Two taxa are HGT-connected in the sense above when the arcs that end at their leaves are.

## Sources

- M. Hendriksen, A. Francis, "Tree-metrizable HGT networks", arXiv:1908.08647 (2019), Definition 6.1 and Theorem 6.2, <https://doi.org/10.48550/arXiv.1908.08647>.
