# Optimal resetting rate for the Brownian mean search time formula

Fix $D>0$ and $x_0>0$. For $r>0$ let

$$
M(r)=\frac{e^{\sqrt{r/D}\,x_0}-1}{r}
$$

be the [Brownian mean search time formula](brownian-mean-search-time-formula.md), and for $z>0$ let $g(z)=(e^z-1)/z^2$ be the [reduced Brownian search time](reduced-brownian-search-time.md). Let $z^*=2+W_0(-2e^{-2})$ be the [dimensionless parameter of the optimal rate](optimal-brownian-resetting-parameter.md), where $W_0$ is the principal real branch of the Lambert $W$ function, and put

$$
r^*=\frac{(z^*)^2D}{x_0^2} .
$$

Then $r^*>0$, and for every $r>0$

$$
M(r)=\frac{x_0^2}{D}\,g\!\left(\sqrt{r/D}\,x_0\right).
$$

The function $M$ has a unique minimum on $(0,\infty)$, attained at $r^*$: $M(r^*)<M(r)$ for every $r>0$ with $r\ne r^*$. Its value is

$$
M(r^*)=\frac{x_0^2}{D}\,\frac{1}{z^*(2-z^*)} .
$$

Numerically, $(z^*)^2\approx2.539638$ and $1/(z^*(2-z^*))\approx1.544139$, each with an error less than $5\cdot10^{-7}$.

See [Optimality equation and critical point of the reduced Brownian search time](optimality-equation-of-the-reduced-search-time.md) for the equation $z/2=1-e^{-z}$, which $z^*$ solves, and for the sign of $g'$.

## Remarks

- By [Exact mean first-passage time of Brownian motion under Poisson resetting](brownian-resetting-exact-mfpt.md), $M(r)$ is the mean first-passage time to $0$ of a one-dimensional Brownian motion with diffusivity $D$ started at $x_0$ and subject to independent Poisson resetting to $x_0$ at rate $r>0$. So $r^*$ is the unique resetting rate in $(0,\infty)$ that minimises this mean time.
- The map $r\mapsto z=\sqrt{r/D}\,x_0$ is a bijection of $(0,\infty)$ onto itself with inverse $z\mapsto Dz^2/x_0^2$. It carries the minimisation of $M$ to that of $g$.

These remarks are not part of the formal statement.

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 3.3, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
