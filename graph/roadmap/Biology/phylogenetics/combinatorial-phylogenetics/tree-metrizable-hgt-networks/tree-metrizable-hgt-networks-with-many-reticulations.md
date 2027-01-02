# Tree-metrizable network with horizontal gene transfer

A *horizontal gene transfer network*, or *HGT network*, on a set $X$ of taxa is a finite directed graph $N$ without directed cycles, together with a set of *transfer arcs*, with the following properties. The arcs that are not transfer arcs are the *tree arcs*.

- $N$ has a root of in-degree $0$ and out-degree $2$. Every other vertex is a leaf, of in-degree $1$ and out-degree $0$, a tree vertex, of in-degree $1$ and out-degree $2$, or a reticulation vertex, of in-degree $2$ and out-degree $1$. The leaves are labelled bijectively by $X$.
- Every transfer arc ends at a reticulation vertex, and every reticulation vertex is the head of exactly one transfer arc.
- Every vertex other than the root and the leaves is the tail of at least one tree arc.
- There is a function $t$ from the vertices to $\mathbb R$ with $t(u) \lt t(v)$ for every tree arc from $u$ to $v$ and $t(u)=t(v)$ for every transfer arc from $u$ to $v$.

A *tree* on $X$ is an HGT network on $X$ without transfer arcs, that is, a rooted binary tree with at least two leaves, which are labelled bijectively by $X$.

A *choice of parents* of $N$ is a set $K$ of arcs that contains exactly one arc into each vertex other than the root. The arcs in $K$ form a tree in which every vertex is reached from the root. For real numbers $w(e)$ on the arcs of $N$ and taxa $x,y$, let $d_{K,w}(x,y)$ be the length of the path between the leaves $x$ and $y$ in this tree, where a tree arc $e$ has length $w(e)$ and a transfer arc has length $0$.

*Admissible* arc lengths and probabilities on $N$ are real numbers $w(e)$ and $\alpha(e)$ on its arcs with $w(e) \gt 0$ for every tree arc $e$, with $0 \lt \alpha(e) \lt 1$ for every arc $e$ into a reticulation vertex, and with $\alpha(e)+\alpha(f)=1$ for the two arcs $e\ne f$ into each reticulation vertex. They give the distance

$$d_{N,w,\alpha}(x,y)=\sum_K\Big(\prod_e\alpha(e)\Big)\,d_{K,w}(x,y),$$

where $K$ runs over the choices of parents of $N$ and $e$ over the arcs in $K$ that end at a reticulation vertex. An empty product is $1$.

For a tree $T$ on $X$, the network $N$ is *$T$-metrizable* when there are admissible $w$ and $\alpha$ on $N$ and positive lengths on the arcs of $T$ such that, for all $x,y\in X$, the distance $d_{N,w,\alpha}(x,y)$ is the length of the path between the leaves $x$ and $y$ in $T$.

The network $N$ is *tree-metrizable* when it is $T$-metrizable for some tree $T$ on $X$.

See [Tree-metrizability of leaf-grafts of HGT networks](tree-metrizability-of-leaf-grafts-of-hgt-networks.md), [Level-2 tree-metrizable HGT networks with a non-trivial transfer arc](level-2-tree-metrizable-hgt-networks-with-a-non-trivial-transfer-arc.md), [Non-trivial transfer arcs of caterpillar networks](non-trivial-transfer-arcs-of-caterpillar-networks.md), [Metrizability of caterpillar networks on their displayed trees](metrizability-of-caterpillar-networks-on-their-displayed-trees.md), [Metrizable HGT networks over a tree of given height](metrizable-hgt-networks-over-a-tree-of-given-height.md), [HGT networks on four taxa that display all three quartets](hgt-networks-on-four-taxa-that-display-all-three-quartets.md) and [Minimal support networks of level-2 tree-metrizable HGT networks](minimal-support-networks-of-level-2-tree-metrizable-hgt-networks.md) for results on these networks.

## Remarks

A *[tree metric](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric.md)* on a finite set $X$ is a function that is given by the path lengths between vertices of a finite tree with positive edge lengths, where the elements of $X$ are assigned to vertices. Distinct elements may share a vertex, and vertices of any degree are allowed, so such a tree is more general than the trees on $X$ above. By [Buneman's four-point theorem](../../../../GraphTheory/graph-families-and-operations/tree-metrics-and-the-four-point-condition/is-tree-metric-iff-four-point-condition.md), a real function $d$ on pairs of elements of $X$ with $d(x,x)=0$ and $d(x,y)=d(y,x)$ is a tree metric if and only if for all $x_1,x_2,x_3,x_4\in X$ two of the sums $d(x_1,x_2)+d(x_3,x_4)$, $d(x_1,x_3)+d(x_2,x_4)$ and $d(x_1,x_4)+d(x_2,x_3)$ are equal and at least the third. So the distance $d_{N,w,\alpha}$ is a tree metric if and only if it satisfies this condition for all $x_1,x_2,x_3,x_4\in X$.

In a wider sense the tree $T$ may be any tree, not only a binary one: $N$ is *$T$-metrizable* if some choice of such weights and probabilities makes $d_N$ a tree metric of the unweighted tree $T$. Here $d_N$ is the distance $d_{N,w,\alpha}$, and the weights and probabilities are admissible $w$ and $\alpha$. This is wider than the definition above, since $T$ may then have vertices of any degree, as a star has, while the trees on $X$ above are binary.

## Sources

- M. Hendriksen, A. Francis, "Tree-metrizable HGT networks", arXiv:1908.08647 (2019), Definitions 2.1, 2.3 and 2.5, Theorem 2.2 and Section 2.3, <https://doi.org/10.48550/arXiv.1908.08647>.
