# Brownian mean search time formula under resetting

For real numbers $D$, $x_0$ and $r$, the Brownian mean search time formula is

$$
M(r)=\begin{cases}\dfrac{e^{\sqrt{r/D}\,x_0}-1}{r}&\text{if }D\ne0\text{ and }r/D>0,\\[2ex]0&\text{otherwise.}\end{cases}
$$

The first case contains all $D>0$, $x_0>0$ and $r>0$; there $D$ stands for a diffusivity, $x_0$ for an initial distance to a target and $r$ for a resetting rate. The value $0$ in the second case is a convention.

See [Optimal resetting rate for the Brownian mean search time formula](brownian-resetting-optimal-rate-transcendental-equation.md) for the minimum of $M$ over $r>0$ when $D,x_0>0$.

## Remarks

By [Exact mean first-passage time of Brownian motion under Poisson resetting](brownian-resetting-exact-mfpt.md), for $D,x_0,r>0$ the number $M(r)$ is the mean first-passage time to $0$ of a one-dimensional Brownian motion with diffusivity $D$ started at $x_0$ and subject to independent Poisson resetting to $x_0$ at rate $r$. This is not part of the definition.

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 3.3, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
