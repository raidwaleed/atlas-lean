# Bounded sums of nonnegative separators

Let $C$ be any subset of real $L^1(P)$ on a probability space $(\Omega,\mathcal F,P)$. Let $(Y_j)_{j\in J}$ be a finite or countable family of bounded nonnegative measurable functions satisfying $E[Y_jX]\le0$ for all $X\in C$. Let $c_j>0$ be real constants. If the pointwise sum $Y=\sum_{j\in J}c_jY_j$ is bounded above by a finite constant $B\ge0$, then $Y$ is measurable,

$$E[YX]\le0\quad(X\in C),\qquad \{Y>0\}=\bigcup_{j\in J}\{Y_j>0\}.$$

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Convergence criterion for monotone real sequences](../../../Analysis/sequences-and-series/limits-of-real-sequences/monotone-convergence.md): partial sums over an increasing finite exhaustion converge pointwise, since they increase and are bounded by $B$.
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md): their limit is measurable.
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md): every finite partial sum and the limit are bounded multipliers on $L^1$ in the sense that their products with $X$ are integrable.
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): the finite sums paired with $X$ have expectations $\sum_{j\in F}c_j E[Y_jX]\le0$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for a fixed $X$, the products are dominated by the integrable $B|X|$.
- [Limits preserve non-strict inequalities](../../../Topology/ordered-topological-spaces/limits-preserve-non-strict-inequalities.md): compare the convergent expectations with the constant sequence zero.

## Expansion

Although the coefficients and functions are nonnegative, the products with $X$ can have either sign. This is why the bounded sum is used before passing to the limit in the integrals. Pointwise, a positive summand forces a positive sum; if none is positive, every finite partial sum is zero.

## Sources

- The result is derived here.
