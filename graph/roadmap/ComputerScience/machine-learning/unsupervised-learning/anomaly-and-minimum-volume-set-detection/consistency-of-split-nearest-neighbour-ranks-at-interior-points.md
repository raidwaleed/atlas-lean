# Consistency of split nearest-neighbour ranks at interior points

Let $P_0$ have a continuous, strictly positive density $f_0$ on $[0,1]^d$, $d\ge 1$. Use Euclidean distance and the uniform mixing density $f_1=1$. Fix an interior point $\eta$ such that $P_0(f_0(X)=f_0(\eta))=0$ for $X\sim P_0$.

For each integer $m\ge 1$, take $2m+1$ independent observations of law $P_0$ in blocks $S_1=(X_0,\ldots,X_m)$ and $S_2=(X_{m+1},\ldots,X_{2m})$. All samples are defined on a common probability space. No independence between different sample sizes is required. For a fixed real $c>0$ take the integer rank

$$K_m=\min\{m,\max\{1,\lceil c m^{2/5}\rceil\}\}.$$

Let $R_1(X_i)$ be the $K_m$-th smallest distance from $X_i$ to the other observations in $S_1$, omitting only index $i$. Let $R_2(\eta)$ be the $K_m$-th smallest distance from $\eta$ to the observations in $S_2$. Count distances with multiplicity. Then almost surely as $m\to\infty$,

$$\widehat p_m(\eta)=\frac1m\sum_{i=0}^m\mathbf 1\{R_2(\eta)\le R_1(X_i)\}\ \longrightarrow\ p(\eta)=P_0(f_0(X)\le f_0(\eta)).$$

The divisor is $m$ for $m+1$ summands. This is a pointwise result for the split score, not a uniform assertion over test points.

## Remarks

The source's claims beyond the statement above.

Zhao and Saligrama (2009), §3, Theorem 2, p. 5 (not read; unverified), claim convergence at each fixed point of the cube for a suitable rank. The assumptions attributed to that result are $f_0\ge\beta>0$ on its support and $\nabla^2 f_0(x)\preceq M$ everywhere for a fixed matrix $M$ whose largest eigenvalue is at most $\lambda_M$. The argument considers uniform mixing and Euclidean distance, §3, pp. 5, 7 (not read; unverified).

Zhao and Saligrama (2009), §3, Lemmas 3–4, pp. 5–6 (not read; unverified), use the density-dependent expression

$$K=(1-2m^{-1/6})m^{2/5}(f_0(\eta)-\Delta_1),\qquad \Delta_1=\frac{\lambda_M m^{-6/(5d)}}{2\pi e(d+2)},$$

where $\pi$ denotes the circle constant. Zhao and Saligrama (2009), §3, Lemma 5, p. 7 (not read; unverified), instead use $K=c m^{2/5}$ for concentration about the expectation over $S_1$. Neither expression specifies integer rounding. The clipped rank and interior-point conditions above are sufficient conditions for the stated limit.

## Depends on

- [Split-sample K-LPE score](split-sample-k-lpe-score.md): the two blocks, distance ranks and divisor.
- [Likelihood-ratio p-value for anomaly detection](anomaly-likelihood-ratio-p-value.md): the inclusive tail convention for $1/f_0$ at the fixed point. Only this level is required to have zero nominal mass.

## Proof depends on

- [Multiplicative Chernoff bounds for independent scores](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md): counts inside balls conditional on a single center.
- [Product measure by horizontal sections](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-horizontal.md): integration of the conditional radius bounds over the random center.
- [McDiarmid's inequality, upper tail](../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-sub-integral-ge-le-of-bound.md) and [lower tail](../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-integral-sub-ge-le-of-bound.md): empirical fractions of fixed sets of centers.
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md): summable failure probabilities over sample sizes.

## Related topics

- [K-LPE anomaly score](k-lpe-score.md) and [K-LPE anomaly test](k-lpe-test.md): the unsplit statistic and decision rule are distinct from the split procedure.

## Expansion

Separate concentration of radii in the interior from control of the empirical fractions near the boundary and near the density level of the test point.

## Sources

- M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf), Advances in Neural Information Processing Systems 22 (2009), §3, Theorem 2, p. 5 (not read; unverified), and Lemmas 3–5, pp. 5–7 (not read; unverified), for the split statistic and rank conventions. The sufficient conditions and pointwise consistency result are derived here.
