# Rooted trees with the f2 matrix of a star tree

Consider a real-valued, square-integrable [drift model](../patterson-s-f-statistics/drift-model.md) on a finite set $P$ of $n \ge 2$ populations, which is
that of a rooted tree: the lineage weight $w(i, e)$ is $1$ if the edge $e$ lies on the path from the root to $i$, and $0$ otherwise.
In the first case $i$ is called *below* $e$. Let $\ell_e$ be the drift lengths.

The model has the [$f_2$](../patterson-s-f-statistics/f2.md) matrix of a [star tree with nonnegative pendant lengths](f-equivalence-classes-of-drift-models.md)
if and only if for every edge $e$ with $\ell_e > 0$ the number of populations below $e$ is $0$, $1$, $n - 1$ or $n$.

If this fails for an edge $e$, then for any two populations $i, j$ below $e$ and any two populations $k, l$ that are not below $e$

$$
f_4(i, k; j, l) \ge \ell_e > 0 .
$$

## Depends on

- [Admixture-graph drift model](../patterson-s-f-statistics/drift-model.md)
- [f2 statistic](../patterson-s-f-statistics/f2.md)
- [f4 statistic](../patterson-s-f-statistics/f4.md)
- [Which drift models have the f-statistics of a star tree](f-equivalence-classes-of-drift-models.md), for star trees and the criterion $f_2(i,j)=s_i+s_j$

## Proof depends on

- [Drift private to single populations gives a star](drift-private-to-single-populations-gives-a-star.md), for the converse
- [f4 in the drift model](../patterson-s-f-statistics/f4-freq.md)
- [f4 in terms of f2](../patterson-s-f-statistics/f4-eq-f2.md)
- [Drift lengths are nonnegative](../patterson-s-f-statistics/len-nonneg.md)
- [On a tree edges on a common lineage are traversed by nested sets](../../admixture-graph-models/tree-shaped-admixture-graphs-and-the-four-point/weight-laminar-of-is-tree.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
