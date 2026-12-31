# Star equivalence of trees and of models with private drift

Call a [drift model](../patterson-s-f-statistics/drift-model.md) on a finite set $P$ of $n\ge2$ populations *star-equivalent* if it has the [$f_2$](../patterson-s-f-statistics/f2.md) matrix of a [star tree with nonnegative pendant lengths](f-equivalence-classes-of-drift-models.md). For two classes of models this can be read off from the edges of positive drift length:

- [Drift private to single populations gives a star](drift-private-to-single-populations-gives-a-star.md): if every such edge distinguishes at most one population from the others, the model is star-equivalent, and the pendant lengths have a formula. This covers admixture graphs in which every such edge leads to at most one of the populations.
- [Rooted trees with the f2 matrix of a star tree](trees-with-the-f2-matrix-of-a-star-tree.md): the model of a rooted tree is star-equivalent if and only if every such edge has $0$, $1$, $n-1$ or $n$ populations below it. If an edge fails this, an $f_4$ statistic is positive and shows it.

## Related topics

- [A drift model is star-equivalent exactly if its f4 vanish and its f3 are nonnegative](star-equivalence-by-f3-and-f4-statistics.md)
- [On a tree no quartet is split by edges in two different ways](../../admixture-graph-models/tree-shaped-admixture-graphs-and-the-four-point/quartet-compatible-of-is-tree.md)
- [Star tree and admixture model have equal f2](f2-star-eq-f2-admix.md): an admixture model on three populations. It is star-equivalent exactly if $f_3(C; A, B) \ge 0$, although an edge leads to two of them.
- [Buneman split index and split weights of a tree metric](../../../phylogenetics/distance-methods/neighbor-joining/buneman-split-index-and-split-weights-of-a-tree.md)

## Sources

- The results on the two pages above are derived there.
