# Dirac limits of the Ott–Antonsen densities

Let $\psi\in\mathbb R$. For $|\alpha|<1$ let $p_\alpha$ be the [Poisson density](poisson-density.md). As $\alpha\to e^{-i\psi}$ with $|\alpha|<1$, the probability measures $p_\alpha(\theta)\,d\theta$ on $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ converge weakly to the Dirac measure at $\psi$: for every continuous $h:\mathbb T\to\mathbb C$

$$
\int_0^{2\pi}h(\theta)\,p_\alpha(\theta)\,d\theta\longrightarrow h(\psi).
$$

## Depends on

- [Poisson density](poisson-density.md)

## Proof depends on

- [Density and order-parameter moment](poisson-density-moments.md)
- [Convergence of the Fourier series of the Ott–Antonsen density](fourier-series-of-the-ott-antonsen-density.md)
- [Fejér’s theorem: uniform convergence of Cesàro–Fourier means](../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

The coefficient of order $k\ge0$ of $p_\alpha$ is $\overline\alpha^{\,k}$. So the claim holds for trigonometric polynomials, which approximate every continuous function uniformly by Fejér’s theorem.

## Sources

- Derived here.
