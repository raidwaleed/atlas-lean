# Reduced Brownian search time

The reduced Brownian search time is the function $g:\mathbb R\to\mathbb R$ given by

$$
g(z)=\begin{cases}\dfrac{e^z-1}{z^2}&\text{if }z\ne0,\\[2ex]0&\text{if }z=0.\end{cases}
$$

The value at $0$ is a convention.

See [Optimality equation and critical point of the reduced Brownian search time](optimality-equation-of-the-reduced-search-time.md) for the derivative of $g$ on $(0,\infty)$.

## Remarks

For $D,x_0,r>0$ the [Brownian mean search time formula](brownian-mean-search-time-formula.md) is $M(r)=(x_0^2/D)\,g(z)$ with $z=\sqrt{r/D}\,x_0$, so $g$ is this time in units of $x_0^2/D$ as a function of the dimensionless resetting parameter $z>0$. This is not part of the definition.

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 3.3, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
