# Retention of a specified allele

Let $n$ be a positive integer. Fix allele labels $1,\ldots,n$ at one locus
and choose a label $j$ present in a reference population. For a later
snapshot let $p_1,\ldots,p_n$ be nonnegative real frequencies on the same
labels with $\sum_{i=1}^n p_i=1$. Put $S(p)=\{i\in\{1,\ldots,n\}:p_i>0\}$.

The **retention indicator** for $j$ takes values in $\{0,1\}$:

$$
R_j(p)=\mathbf 1_{S(p)}(j)=
\begin{cases}
1 & \text{if }p_j>0,\\
0 & \text{if }p_j=0.
\end{cases}
$$

The choice of $j$ stays fixed. If it was chosen because it was rare at
the reference snapshot, it still counts as retained when it becomes
common. The indicator does not test for continuous presence between
snapshots.

## Depends on

- [Standard simplex](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md) for the frequency vectors.
- [Positive support](../../systems-biology/metabolic-networks/elementary-flux-modes/positive-support.md) for $S(p)$.
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md) for membership of $j$ in $S(p)$, with natural number values.

## Proof depends on

None.

## Sources

The [four diversity comparisons](diversity-comparisons-with-600-gene-copies.md) use this convention with $j=1$. The definition applies `Set.indicatorOne` in `MathlibExt.Algebra.Group.Indicator` to the set underlying `positiveSupport` in `Domains.Biology.Dynamics.EnzymeConstraints`.
