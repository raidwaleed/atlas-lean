# A finite path identity for the expected bottom spacing

Let $X_1,X_2,\ldots$ be independent identically distributed real increments with a continuous probability density $f$ satisfying $f(x)=f(-x)$ for all $x$, and assume $\mathbb E|X_1| < \infty$. Put $S_0=0$ and $S_j=X_1+\cdots+X_j$ for $j\ge1$.

For each $n\ge1$, order $S_0,\ldots,S_n$ from largest to smallest as $M_{1,n},\ldots,M_{n+1,n}$, counting multiplicities. Write $L_n=M_{n,n}-M_{n+1,n}$ for the spacing between the two smallest positions and $y^+=\max(y,0)$ for the positive part. Then $L_n$ is integrable and

$$
\mathbb E[L_n]=\mathbb E[X_1^+]+\frac{\mathbb E[S_n^+]}{n}.
$$

The starting position is included. In particular, $L_1=|X_1|$.

## Depends on

- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)
- [Independence of random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [An integrable function](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)

## Proof depends on

- [Time reversal of a finite random walk](time-reversal-of-a-random-walk.md)
- [Strict ascending ladder epoch](../../random-walk-ladder-epochs/strict-ladder-time.md), with strict ascending records.
- [Height at a finite ascending ladder epoch](../../random-walk-ladder-epochs/strict-ladder-height.md).
- [Spitzer's maximum identity and the Spitzer–Baxter ladder identity](../fluctuation-theory-and-sparre-andersen/spitzer-baxter-combinatorial-identity.md), for the expected maximum and the discrete Wiener–Hopf factorization.
- [Characteristic function of a sum of independent random variables](../../../../characteristic-functions/independence-and-characteristic-functions/characteristic-function-independent-sum.md)
- [Characteristic functions determine finite measures](../../../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)
- [Dominated convergence](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the right derivative of the maximum transform.
- [Layer-cake formula for powers](../../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md), at exponent one.

## Sources

The finite identity is derived here. The reference concerns the limiting first gap for integrable increments of mean zero.

- J. Pitman and W. Tang, *Extreme order statistics of random walks*, Ann. Inst. H. Poincaré Probab. Statist. 59 (2023), 97–116, Corollary 1.5(ii), Eq. (1.14) with $k=1$ (not read; unverified).
