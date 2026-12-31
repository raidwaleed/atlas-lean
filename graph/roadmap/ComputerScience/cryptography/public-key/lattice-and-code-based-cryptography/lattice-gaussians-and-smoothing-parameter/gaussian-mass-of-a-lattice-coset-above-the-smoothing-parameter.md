# Gaussian mass of a lattice coset above the smoothing parameter

Let $L$ be a full-rank lattice in a real inner-product space $E$ of dimension $N\ge1$, let $0<\varepsilon<1$ and let $s\ge\eta_\varepsilon(L)$, the [smoothing parameter](smoothing-parameter.md). Then for every $v\in E$

$$
\frac{1-\varepsilon}{1+\varepsilon}\,\rho_s(L)\le\rho_s(L+v)\le\rho_s(L),
$$

with the [Gaussian mass](discrete-gaussian-on-a-lattice.md) $\rho_s(A)=\sum_{x\in A}e^{-\pi\|x\|^2/s^2}$. More precisely, $\rho_s(L+v)$ lies between $(1-\varepsilon)s^N/\det L$ and $(1+\varepsilon)s^N/\det L$.

## Depends on

- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](discrete-gaussian-on-a-lattice.md)
- [Smoothing parameter of a lattice](smoothing-parameter.md)

## Proof depends on

- [Poisson summation formula in Euclidean space](../../../../../Analysis/harmonic-analysis/fourier-series/tsum-eq-tsum-fourier-euclidean-space.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Fourier transforms under an invertible linear change of variables](../../../../../Analysis/harmonic-analysis/fourier-transform/fourier-transform-of-dilations/fourier-transforms-under-an-invertible-linear-change.md), for the coordinates of the lattice
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md), for the width $s=\eta_\varepsilon(L)$
- [Dual lattice](dual-lattice.md)
- [Shifted lattice Gaussian mass is maximized at the origin](shifted-gaussian-mass-maximized-at-origin.md), for the upper bound

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian Measures", SIAM Journal on Computing 37(1), 2007 (not read; unverified): background, for Gaussians above the smoothing parameter.
- The statement in this form and its proof are derived here.
