# Spiked Wigner model and the BBP spectral phase transition

Fix $\lambda \ge 0$. Let $(Z_{ij})_{1 \le i \le j}$ be independent real random variables on one probability space, with $Z_{ij} \sim \mathcal{N}(0, 1)$ for $i < j$ and $Z_{ii} \sim \mathcal{N}(0, 2)$. For each integer $N \ge 2$ let $W \sim \mathrm{GOE}(N)$ be the symmetric $N \times N$ matrix with entries $W_{ij} = W_{ji} = Z_{ij} / \sqrt{N}$ for $i \le j$, so that $W_{ij} \sim \mathcal{N}(0, 1 / N)$ for $i < j$ and $W_{ii} \sim \mathcal{N}(0, 2 / N)$, and let $x^* \in \mathbb{R}^N$ be a random signal vector independent of $W$. Suppose that $\|x^*\|_2^2 / N \to 1$ almost surely as $N \to \infty$; then, almost surely, $x^* \ne 0$ for all large $N$, and $u$ below is defined. Define the *rank-one spiked Wigner matrix*

$$
Y := \frac{\sqrt{\lambda}}{N}\, x^* (x^*)^\top + W = \sqrt{\lambda}\, \frac{\|x^*\|_2^2}{N}\, u u^\top + W,
\qquad
u := \frac{x^*}{\|x^*\|_2} \in S^{N-1}(1)
$$

(equivalently, rescaling by $\sqrt{N}$ gives the unit-noise-variance channel $\widetilde{Y} = \sqrt{N}\, Y = \sqrt{\lambda / N}\, x^*(x^*)^\top + Z$, where $Z = \sqrt{N}\, W$ is the symmetric matrix with entries $Z_{ij}$ for $i \le j$). Let $\lambda_1(Y) \ge \lambda_2(Y) \ge \dots \ge \lambda_N(Y)$ be the eigenvalues of $Y$, counted with multiplicity, and let $\hat{v}_1 \in S^{N-1}(1)$ be any unit eigenvector associated with $\lambda_1(Y)$.

**Theorem (Féral–Péché, 2007, Theorem 1.1; Benaych-Georges–Nadakuditi, 2011, Theorems 2.1 and 2.3).** As $N \to \infty$:

1. (Subcritical phase $0 \le \lambda \le 1$.) The largest eigenvalue converges to $2$, and the leading eigenvector is asymptotically orthogonal to the planted signal:

$$
\lambda_1(Y) \;\xrightarrow{\;\text{a.s.}\;}\; 2,
\qquad
\langle \hat{v}_1, u \rangle^2 \;\xrightarrow{\;\text{a.s.}\;}\; 0.
$$

2. (Supercritical phase $\lambda > 1$.) A single outlier eigenvalue detaches strictly above $2$, and the leading eigenvector achieves exact nontrivial alignment with $u$:

$$
\lambda_1(Y) \;\xrightarrow{\;\text{a.s.}\;}\; \sqrt{\lambda} + \frac{1}{\sqrt{\lambda}} > 2,
\qquad
\langle \hat{v}_1, u \rangle^2 \;\xrightarrow{\;\text{a.s.}\;}\; 1 - \frac{1}{\lambda} > 0,
$$

while $\lambda_2(Y) \to 2$ almost surely.

## Remarks

The source's claims beyond the statement above. The empirical spectral distribution of $W$ converges almost surely to the semicircle law on $[-2,2]$, and $\lambda_{\max}(W)\to2$ almost surely. For $0\le\lambda\le1$ no eigenvalue of $Y$ detaches from $[-2,2]$ in the limit: $\lambda_1(Y)\to2$ by the theorem, and $\lambda_N(Y)\ge\lambda_N(W)\to-2$, since the spike is positive semidefinite and $-W$ has the law of $W$; the argument for the lower edge is derived here.

The same almost-sure limits hold if the noise matrices for different sizes are coupled arbitrarily on the common probability space, with the stated GOE law and independence from the signal at each size. The argument is derived here. For a unit direction independent of the noise, at each fixed spike strength $s\ge0$ orthogonal invariance removes dependence on the direction, and Gaussian concentration gives summable fixed-tolerance deviations of the top two eigenvalues from their medians. The medians have the limits above with $\lambda=s^2$. Apply this first at rational strengths, then use the eigenvalue Lipschitz bound and $s_N=\sqrt{\lambda}\,\|x^*\|^2/N\to\sqrt{\lambda}$. The squared overlap is a subgradient of the largest eigenvalue as a function of strength. Secant bounds give the derivative of the limiting curve, including zero at the transition; at strength zero use nonnegativity and right secants.

## Proof sketch

For each $\mu > 2$, the quadratic form $u^\top (\mu I - W)^{-1} u$ converges almost surely to $(\mu - \sqrt{\mu^2 - 4})/2$. The almost sure convergence of the largest eigenvalue of $W$ to $2$ ensures that, for each $\mu > 2$, almost surely $\mu I - W$ is invertible for all large $N$.

The proof uses [Wigner's semicircle law](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/wigner-semicircle.md), [Stieltjes transform of a probability measure](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md) and [Bai–Yin theorem](../../../Probability/high-dimensional-probability/random-matrices/operator-norm-of-random-matrices/tendsto-wigner-op-norm-div-sqrt.md).

## Background

- [Low-degree threshold of the spiked Wigner model](../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/spiked-wigner-low-degree-threshold.md)

## Sources

- D. Féral and S. Péché, "The Largest Eigenvalue of Rank One Deformation of Large Wigner Matrices", *Communications in Mathematical Physics* 272 (2007), 185–228, Theorem 1.1, [doi:10.1007/s00220-007-0209-3](https://doi.org/10.1007/s00220-007-0209-3).
- F. Benaych-Georges and R. R. Nadakuditi, "The eigenvalues and eigenvectors of finite, low rank perturbations of large random matrices", *Advances in Mathematics* 227 (2011), 494–521, Theorems 2.1 and 2.3, [doi:10.1016/j.aim.2011.02.007](https://doi.org/10.1016/j.aim.2011.02.007).
- J. Baik, G. Ben Arous, and S. Péché, "Phase transition of the largest eigenvalue for nonnull complex sample covariance matrices", *The Annals of Probability* 33 (2005), 1643–1697 (complex sample-covariance origin of the BBP transition), [doi:10.1214/009117905000000233](https://doi.org/10.1214/009117905000000233).
