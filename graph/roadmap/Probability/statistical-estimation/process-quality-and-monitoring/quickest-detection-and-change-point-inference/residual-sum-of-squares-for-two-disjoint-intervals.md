# Residual sum of squares for two disjoint intervals

Let $Y_1,\ldots,Y_n$ be real numbers. For each nonempty set $B\subseteq\{1,\ldots,n\}$ write its [mean](../../../nonparametric-survival/potential-outcomes-and-causal-identification/sample-mean.md) and its residual sum of squares as

$$
\bar Y_B=\frac{1}{|B|}\sum_{i\in B}Y_i,\qquad
R(B)=\sum_{i\in B}(Y_i-\bar Y_B)^2.
$$

For any two disjoint nonempty intervals $I,J$ of indices, that is, sets of consecutive indices, adjacent to each other or not,

$$
R(I\cup J)=R(I)+R(J)+\frac{|I|\,|J|}{|I|+|J|}(\bar Y_I-\bar Y_J)^2.
$$

## Proof sketch

Put $c=\bar Y_{I\cup J}$. The sum over $I\cup J$ is the sum of the [sums over the two blocks](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-bi-union.md). In each block, replace the center $c$ by the mean of the block:

$$
R(I\cup J)=R(I)+R(J)+|I|(\bar Y_I-c)^2+|J|(\bar Y_J-c)^2.
$$

Since $c=(|I|\bar Y_I+|J|\bar Y_J)/(|I|+|J|)$, the last two terms add up to $\frac{|I|\,|J|}{|I|+|J|}(\bar Y_I-\bar Y_J)^2$. This proof is derived here.

The proof uses [Sum of squared deviations about a point](../../bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sum-sq-sub-eq-sum-sq-sub-sample-mean-add.md).

## Sources

- [Daren Wang, Yi Yu and Alessandro Rinaldo, *Univariate mean change point detection: Penalization, CUSUM and optimality*, Electronic Journal of Statistics 14 (2020), 1917–1961][wang2020univariate], Appendix B, [Lemma 5, equation (20), p. 1936](https://wrap.warwick.ac.uk/135155/7/WRAP-Univariate-mean-change-point-Yu-2020.pdf#page=21).

[wang2020univariate]: https://wrap.warwick.ac.uk/id/eprint/135155/
