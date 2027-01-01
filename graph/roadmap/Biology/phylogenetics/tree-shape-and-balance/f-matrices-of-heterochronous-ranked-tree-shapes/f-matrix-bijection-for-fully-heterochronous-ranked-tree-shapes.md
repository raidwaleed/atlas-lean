# F-matrix bijection for fully heterochronous ranked tree shapes

Let $n\ge 2$. A *fully heterochronous* [ranked tree shape](../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/ranked-tree-shape.md) with $n$ leaves is a rooted binary tree with $n$ unlabeled leaves in which all $2n-1$ nodes, the leaves included, are totally ordered in time (as can happen when the branch lengths of a phylogram are discretized): each leaf is sampled at a time of its own. Let $u_0 \gt u_1 \gt \dots \gt u_{2n-2}$ be the times of the nodes, with time running from the leaves to the root. The [F matrix](../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/f-matrix-2.md) of the ranked tree shape is the lower-triangular $(2n-2)\times(2n-2)$ matrix whose entry $F_{i,j}$, for $0\le j\le i\le 2n-3$, is the number of lineages present during the whole interval $(u_{i+1},u_j)$.

The F matrices of the fully heterochronous ranked tree shapes with $n$ leaves are exactly the lower-triangular $(2n-2)\times(2n-2)$ matrices $F$ of nonnegative integers, with rows and columns numbered from $0$, that satisfy the following constraints:

1. $F_{i,j-1}\le F_{i,j}$ for $1\le j\le i\le 2n-3$;
2. $F_{i-1,j}-1\le F_{i,j}\le F_{i-1,j}$ for $0\le j \lt i\le 2n-3$;
3. $F_{0,0}=2$, $F_{i,i}=F_{i-1,i-1}+1$ or $F_{i,i}=F_{i-1,i-1}-1$ for $0 \lt i \lt 2n-3$, $F_{2n-3,2n-3}=1$, and all diagonal entries are positive;
4. $F_{i,i-1}=F_{i-1,i-1}-1$ for $1\le i\le 2n-3$;
5. for $2\le i\le 2n-3$ and $1\le j\le i-2$,

    $$F_{i,j-1}+F_{i-1,j}-F_{i-1,j-1}-1\le F_{i,j}\le F_{i,j-1}+F_{i-1,j}-F_{i-1,j-1}.$$

A ranked tree shape is determined by its F matrix, by the [unique encoding of ranked tree shapes](../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/f-matrix-distances-between-ranked-tree-shapes/f-matrix-encoding-and-metrics-on-ranked-tree-shapes.md). Hence the fully heterochronous ranked tree shapes with $n$ leaves are in bijection with these matrices.

See [F matrices of isochronous ranked tree shapes](f-matrices-of-isochronous-ranked-tree-shapes.md) for leaves sampled at the same time, [diagonals of F matrices of fully heterochronous ranked tree shapes](diagonals-of-f-matrices-of-fully-heterochronous-ranked-tree-shapes.md) and [filling fully heterochronous F matrices entry by entry](filling-fully-heterochronous-f-matrices-entry-by-entry.md).

## Proof sketch

The diagonal entry $F_{i,i}$ is the number of lineages in the interval $(u_{i+1},u_i)$. From the root to the leaves it rises by one at each coalescence and falls by one at each sampling event. It starts with the two lineages below the root and ends with the lineage of the last sampled leaf.

At $u_i$, going from the root to the leaves, one lineage ends. So $F_{i-1,j}-F_{i,j}$, for $j \lt i$, is $1$ if this lineage was present since $u_j$, and $0$ otherwise. This gives constraint 2, and constraint 4 is the case $j=i-1$. The difference can only grow with $j$, which gives constraint 5. A lineage that is present since $u_{j-1}$ is present since $u_j$, which gives constraint 1.

Conversely, let a matrix with these constraints be given. For $j \lt i$ the differences $F_{i-1,j}-F_{i,j}$ are $0$ or $1$, they do not decrease with $j$, and the last one is $1$. Let $j$ be the smallest index with difference $1$, and let a lineage that began at $u_j$ end at $u_i$. There is one: for $j\ge 1$, $F_{i-1,j}-F_{i-1,j-1}=F_{i,j}-F_{i,j-1}+1\ge 1$ by constraint 1, and $F_{i-1,0}=F_{i,0}+1\ge 1$ if $j=0$. The diagonal tells whether $u_i$ is a coalescence or a sampling event. So the tree can be built from the root, one node at a time.

## Sources

- C. Jennings-Shaffer, Z. Chen, J. A. Palacios and F. A. Matsen IV, "Generalizing matrix representations to fully heterochronous ranked tree shapes", *Bulletin of Mathematical Biology* 88(5) (2026), 85, Theorem 2, <https://doi.org/10.1007/s11538-026-01632-4> (preprint arXiv:2510.27030).
