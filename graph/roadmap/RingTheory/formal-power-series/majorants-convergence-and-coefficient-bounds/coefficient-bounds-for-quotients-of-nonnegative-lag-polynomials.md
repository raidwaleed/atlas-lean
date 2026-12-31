# Coefficient bounds for quotients of nonnegative lag polynomials

Let $p,q\ge1$, and let $\alpha_1,\dots,\alpha_q\ge0$ and $\beta_1,\dots,\beta_p\ge0$ be real numbers. Put

$$
A=\sum_{i=1}^q\alpha_i,\qquad B=\sum_{j=1}^p\beta_j .
$$

The power series $1-\sum_j\beta_jz^j$ is invertible in $\mathbb R[[z]]$. Define its inverse and the lag quotient by

$$
\Bigl(1-\sum_{j=1}^p\beta_jz^j\Bigr)^{-1}=\sum_{k\ge0}b_kz^k,\qquad
\frac{\sum_{i=1}^q\alpha_iz^i}{1-\sum_{j=1}^p\beta_jz^j}=\sum_{k\ge1}\psi_kz^k .
$$

Let $0<\rho<1$ and suppose that $B\le\rho$. Then

$$
0\le b_k\le\rho^{k/p}\quad(k\ge0),\qquad
0\le\psi_k\le A\,\rho^{(k-q)/p}\quad(k\ge1),
$$

and

$$
\sum_{k\ge0}b_k=\frac1{1-B},\qquad \sum_{k\ge1}\psi_k=\frac A{1-B}.
$$

The bounds are uniform. On a compact set of parameters $(\alpha,\beta)$ with $\sum_j\beta_j<1$ throughout, one $\rho<1$ serves for all of them, and $A$ is bounded.

## Depends on

- [Coefficient of a formal power series](../../../Algebra/polynomials/formal-power-series-in-one-variable/coefficient-of-a-formal-power-series.md)
- [Units of the power series ring](../units-order-and-completion/unit-criterion.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [The geometric series of a real ratio](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [The convolution sum gives the product of two sums](../../../Analysis/sequences-and-series/convergence/convergence-tests/cauchy-product-of-absolutely-summable-series/the-convolution-sum-gives-the-product-of-two-sum.md), for the values of the two sums
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), for the maximum of $B$ on a compact set of parameters

## Related results

- [Asymptotic normality of the GARCH quasi-maximum likelihood estimator](../../../Probability/markov-chains/autoregressive-processes/arma-models-and-autoregressive-inference/consistency-and-normality-of-the-gaussian-garch-estimator.md): $\psi_k$ is the weight of the squared observation $k$ steps back in the variance filter.
- [Coefficient bound for the inverse of a power series](geometric-majorants-of-rational-multivariate-pow/coeff-inv-le.md), for several variables and a general majorant.

## Sources

- D. Straumann and T. Mikosch, *Quasi-maximum-likelihood estimation in conditionally heteroscedastic time series: A stochastic recurrence equations approach*, [arXiv:math/0702692v1](https://arxiv.org/abs/math/0702692v1), §5.2, (5.5)–(5.8), pp. 30–32, for the filter step in the asymmetric model (not read; unverified).
- The bounds and their proof are derived here.
