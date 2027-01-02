# Convergence of the Fourier series of the Ott–Antonsen density

Let $\alpha\in\mathbb C$ and $\theta\in\mathbb R$. The partial sums

$$
1+\sum_{n=1}^{N}\bigl(\alpha^ne^{in\theta}+\overline{\alpha}^{\,n}e^{-in\theta}\bigr)
$$

converge as $N\to\infty$ if and only if $|\alpha|<1$. In that case the limit is

$$
\frac{1-|\alpha|^2}{|1-\alpha e^{i\theta}|^2}=2\pi\,p_\alpha(\theta),
$$

where $p_\alpha$ is the [Poisson density](poisson-density.md).

## Depends on

- [Poisson density](poisson-density.md)

## Proof depends on

- [Rational form of the Ott–Antonsen density](poisson-density-eq-div-norm-sq.md)
- [Bilateral geometric series for the Poisson kernel](../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/poisson-kernel/has-sum-poisson-kernel-circle.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

For $|\alpha|<1$ this is the geometric series. For $|\alpha|\ge1$ the terms do not tend to $0$, at any $\theta$.

## Sources

- E. Ott and T. M. Antonsen, Low dimensional behavior of large systems of globally coupled oscillators, Chaos 18 (2008), 037113, <https://arxiv.org/abs/0806.0004>, the Fourier series before Eq. (6) and its sum, Eq. (8) (not read; unverified). The divergence for $|\alpha|\ge1$ is derived here.
