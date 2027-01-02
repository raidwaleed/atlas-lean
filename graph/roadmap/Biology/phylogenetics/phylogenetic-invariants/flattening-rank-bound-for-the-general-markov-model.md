# Edge flattenings of the general Markov model have rank at most the number of states

This node covers the following result. For the $\kappa$-state general Markov model on a tree $T$ and an edge $e$ inducing the split $A \mid B$ of the leaves, the flattening $\mathrm{Flat}_e(P)$ of any leaf distribution $P$ of the model, the $\kappa^{|A|} \times \kappa^{|B|}$ matrix of $P$, has the form $M_1^{\mathsf T} \operatorname{diag}(\pi) M_2$ with Markov matrices $M_1, M_2$ and $\pi$ the distribution at an endpoint of $e$. Hence it has rank at most $\kappa$ and all its $(\kappa+1) \times (\kappa+1)$ minors vanish.

## Depends on

- [Tree](../../../GraphTheory/paths-cycles-connectivity/trees/tree.md): $T$ is finite, with no binary branching requirement.
- [Stochastic parameters](general-markov-flattening/is-stochastic.md): a root distribution and one Markov matrix per edge directed away from the root.
- [Joint distribution on the vertices](general-markov-flattening/tree-joint.md): $\pi$ is its marginal at an endpoint of $e$.
- [Leaf distribution](general-markov-flattening/leaf-dist.md): the leaf map is the inclusion of the leaves in the vertex set.
- [Flattening](general-markov-flattening/flatten.md): the rows and columns are indexed by assignments of states to the leaves on the two sides of $e$.
- [Diagonal matrix](../../../LinearAlgebra/special-matrices/diagonal-matrices/putting-a-family-on-the-diagonal.md)
- [Matrix rank](../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)

## Proof depends on

- [Rank of a product of matrices](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-matrix-product/rank-of-a-product.md)
- [The rank of a matrix is the largest order of a nonzero minor](../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-is-the-largest-order-of-a-nonzero-minor.md)

## Sources

- E. S. Allman and J. A. Rhodes, Phylogenetic ideals and varieties for the general Markov model, Adv. Appl. Math. 40 (2008), 127–148. <https://doi.org/10.1016/j.aam.2006.10.002>
