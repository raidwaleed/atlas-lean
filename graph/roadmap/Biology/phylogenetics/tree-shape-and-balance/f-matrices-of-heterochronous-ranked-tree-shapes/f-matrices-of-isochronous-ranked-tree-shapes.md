# F matrices of isochronous ranked tree shapes

Let $n\ge 2$. An *isochronous* [ranked tree shape](../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/ranked-tree-shape.md) with $n$ leaves is a rooted binary tree with $n$ unlabeled leaves, all sampled at the same time, in which the $n-1$ internal nodes are totally ordered in time. Let $u_0 \gt u_1 \gt \dots \gt u_{n-2}$ be the times of the internal nodes and $u_{n-1}$ the sampling time, with time running from the leaves to the root. The [F matrix](../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/f-matrix-2.md) of the ranked tree shape is the lower-triangular $(n-1)\times(n-1)$ matrix whose entry $F_{i,j}$, for $0\le j\le i\le n-2$, is the number of lineages present during the whole interval $(u_{i+1},u_j)$.

The F matrices of the isochronous ranked tree shapes with $n$ leaves are exactly the lower-triangular $(n-1)\times(n-1)$ matrices $F$ of nonnegative integers, with rows and columns numbered from $0$, that satisfy the following constraints:

1. $F_{i,j-1}\le F_{i,j}$ for $1\le j\le i\le n-2$;
2. $F_{i-1,j}-1\le F_{i,j}\le F_{i-1,j}$ for $0\le j \lt i\le n-2$;
3. for $2\le i\le n-2$ and $1\le j\le i-2$,

    $$F_{i,j-1}+F_{i-1,j}-F_{i-1,j-1}-1\le F_{i,j}\le F_{i,j-1}+F_{i-1,j}-F_{i-1,j-1};$$

4. $F_{i,i}=i+2$ for $0\le i\le n-2$, and $F_{i,i-1}=i$ for $1\le i\le n-2$.

A ranked tree shape is determined by its F matrix, by the [unique encoding of ranked tree shapes](../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/f-matrix-distances-between-ranked-tree-shapes/f-matrix-encoding-and-metrics-on-ranked-tree-shapes.md). Hence the isochronous ranked tree shapes with $n$ leaves are in bijection with these matrices.

See [F-matrix bijection for fully heterochronous ranked tree shapes](f-matrix-bijection-for-fully-heterochronous-ranked-tree-shapes.md) for leaves that are sampled at pairwise distinct times, and [F-matrix encoding and metrics on ranked tree shapes](../../../coalescent-theory/ranked-labeled-histories-of-coalescent-trees/f-matrix-distances-between-ranked-tree-shapes/f-matrix-encoding-and-metrics-on-ranked-tree-shapes.md) for the case of a single leaf.

## Remarks

If the matrix is filled row by row, and from left to right in each row, with the diagonal and the subdiagonal of constraint 4, then each entry $F_{i,j}$ with $j\le i-2$ can be set to either of the two bounds

$$\max(F_{i,j-1},\ F_{i-1,j}-1,\ F_{i,j-1}+F_{i-1,j}-F_{i-1,j-1}-1)\quad\text{and}\quad\min(F_{i-1,j},\ F_{i,j-1}+F_{i-1,j}-F_{i-1,j-1}),$$

where an entry with a negative index is read as $0$, and the filling can always be completed to an F matrix of an isochronous ranked tree shape with $n$ leaves. This is not part of the formal statement.

## Proof sketch

There are two lineages below the root. At $u_i$, for $1\le i\le n-2$, going from the root to the leaves, one lineage ends and two begin. This gives $F_{i,i}=i+2$. For $j \lt i$ the difference $F_{i-1,j}-F_{i,j}$ is $1$ if the lineage that ends at $u_i$ was present since $u_j$, and $0$ otherwise. So it is $0$ or $1$, it does not decrease with $j$, and it is $1$ for $j=i-1$. This gives constraints 2 and 3 and $F_{i,i-1}=F_{i-1,i-1}-1=i$. A lineage that is present since $u_{j-1}$ is present since $u_j$, which gives constraint 1.

Conversely, let a matrix with these constraints be given. For $1\le i\le n-2$ let $j$ be the smallest index with $F_{i-1,j}-F_{i,j}=1$, and let a lineage that began at $u_j$ split at $u_i$. There is one: for $j\ge 1$, $F_{i-1,j}-F_{i-1,j-1}=F_{i,j}-F_{i,j-1}+1\ge 1$ by constraint 1, and $F_{i-1,0}=F_{i,0}+1\ge 1$ if $j=0$. So the tree can be built from the root, one internal node at a time, and the $n$ lineages after $u_{n-2}$ end in the leaves.

## Sources

- C. Jennings-Shaffer, Z. Chen, J. A. Palacios and F. A. Matsen IV, "Generalizing matrix representations to fully heterochronous ranked tree shapes", *Bulletin of Mathematical Biology* 88(5) (2026), 85, Theorem 1, <https://doi.org/10.1007/s11538-026-01632-4> (preprint arXiv:2510.27030).
