# Identifying the mean of the limiting two ladder minimum

Let $S_0=0$ and $S_j=X_1+\cdots+X_j$ for $j\ge1$, where the real increments are independent and identically distributed with a continuous symmetric density and $\mathbb E|X_1| < \infty$. For $n\ge1$ let $L_n$ be the difference between the second smallest and smallest of $S_0,\ldots,S_n$, and let $d_{1,n}$ be the difference between the largest and second largest. Count positions with multiplicity.

Let $T=\inf\{j\ge1:S_j>0\}$ be the first strict ascending ladder epoch, which is almost surely finite. Put $H=S_T$ and let $H'$ be an independent copy of $H$. The stationary first gap has the law of $D=\min(H,H')$.

The expected bottom and top gaps both converge to the mean of $D$:

$$
\lim_{n\to\infty}\mathbb E[L_n]
=\lim_{n\to\infty}\mathbb E[d_{1,n}]
=\mathbb E[D]=\mathbb E[X_1^+]=\tfrac12\mathbb E|X_1| < \infty,
$$

where $X_1^+=\max(X_1,0)$. Neither a finite second moment of $X_1$ nor a finite first moment of $H$ is assumed.

## Depends on

- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)
- [An integrable function](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Independence of random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Stationary first gap of a continuous symmetric walk via ladder heights](stationary-first-gap-via-ladder-heights.md), for the law of $D$.

## Proof depends on

- [A finite path identity for the expected bottom spacing](a-finite-path-identity-for-the-expected-bottom-spacing.md)
- [Top and bottom gaps of a random walk have the same law](equal-laws-of-the-extreme-gaps.md)
- [Variance of a finite sum](../../../../moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md), for bounded truncations of the increments.
- [Spitzer–Baxter ladder identity](../fluctuation-theory-and-sparre-andersen/spitzer-baxter-combinatorial-identity.md), for the discrete Wiener–Hopf factorization.
- [Characteristic functions determine finite measures](../../../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)
- [Dominated convergence](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the bounded tests of the ladder factorization.
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Sources

The mean identification is derived here. The following reference gives the context of integrable increments of mean zero.

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, Corollary 1.5(ii), Eq. (1.14) with $k=1$ (not read; unverified).
