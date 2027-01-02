# Limiting size and power of the independent split-score test

Let $P_0$ have a continuous, strictly positive density $f_0$ on $[0,1]^d$, $d\ge 1$. Assume $f_0(X)$ has no atoms for $X\sim P_0$. For $0\le\pi\le 1$ let $P_\pi$ have density $(1-\pi)f_0+\pi$ on the cube. Fix $0 < \alpha < 1$.

For each $m\ge 1$ form the Euclidean split-sample K-LPE score $\widehat p_m$ from independent nominal observations in blocks of sizes $m+1$ and $m$, with divisor $m$ and rank $K_m=\min\{m,\max\{1,\lceil c m^{2/5}\rceil\}\}$ for a fixed $c>0$. Let the test point $\eta$ have law $P_\pi$ independently of the whole training sequence. Put $p(x)=P_0(f_0(X)\le f_0(x))$.

Reject when $\widehat p_m(\eta)\le\alpha$. For each fixed $\pi$, the rejection probability over the training sample and the test point satisfies

$$\lim_{m\to\infty}\Pr\{\widehat p_m(\eta)\le\alpha\}=P_\pi\{x:p(x)\le\alpha\}.$$

The limit is $\alpha$ under the null $\pi=0$. For each $0 < \pi\le 1$ it is the maximum power of a population test of size at most $\alpha$. The claim does not concern a test point selected from the training data or exact size at finite sample sizes.

## Remarks

The source's claims beyond the statement above.

Zhao and Saligrama (2009), §3, p. 4 (not read; unverified), present asymptotic optimality as the intended consequence of consistency. The conclusion above uses independence and an atomless distribution of nominal density values.

## Depends on

- [Split-sample K-LPE score](split-sample-k-lpe-score.md): the rank statistic used to reject.
- [Population p-value test for mixture alternatives](mixture-anomaly-test.md): the size and power comparison for the uniform mixing density.

## Proof depends on

- [Likelihood-ratio tail tests with and without atoms](likelihood-ratio-tail-tests-with-and-without-atoms.md): calibration and optimality of the limiting test.
- [Consistency of split nearest-neighbour ranks at interior points](consistency-of-split-nearest-neighbour-ranks-at-interior-points.md): almost sure convergence at each fixed interior point.
- [Product measure by horizontal sections](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-horizontal.md): integration of the training failure probabilities over the independent test point.
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): passage from rejection indicators to probabilities.

## Expansion

Separate convergence at an independent test point from convergence of the rejection indicators at a threshold of probability zero.

## Sources

- M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf), Advances in Neural Information Processing Systems 22 (2009), §3, Definition 1 and Theorem 1, pp. 4–5 (not read; unverified), and Theorem 2, p. 5 (not read; unverified), for the population test and split-score setting. The limiting size and power under the stated assumptions are derived here.
