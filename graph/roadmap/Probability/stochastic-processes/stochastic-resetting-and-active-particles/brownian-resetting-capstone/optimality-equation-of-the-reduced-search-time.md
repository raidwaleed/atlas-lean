# Optimality equation and critical point of the reduced Brownian search time

Let $z^*=2+W_0(-2e^{-2})$ be the [dimensionless parameter of the optimal Brownian resetting rate](optimal-brownian-resetting-parameter.md), where $W_0$ is the principal real branch of the Lambert $W$ function. For $z>0$ let $g(z)=(e^z-1)/z^2$ be the [reduced Brownian search time](reduced-brownian-search-time.md), and for $z\in\mathbb R$ let

$$
b(z)=\frac z2-1+e^{-z} .
$$

**The equation.** For $z>0$,

$$
\frac z2=1-e^{-z}\quad\text{if and only if}\quad z=z^* .
$$

Moreover $\ln2<z^*<2$ and $1.59362426003\le z^*\le1.593624260045$.

**The function $b$.** For every real $z$, $b'(z)=\tfrac12-e^{-z}$ and $b''(z)=e^{-z}$. The function $b$ is strictly convex on $\mathbb R$, strictly decreasing on $(-\infty,\ln2]$ and strictly increasing on $[\ln2,\infty)$. Its values satisfy $b(0)=0$, $b(\ln2)=(\ln2-1)/2<0$ and $b(z)\to\infty$ as $z\to\infty$.

**The derivatives of $g$.** For every $z>0$,

$$
g'(z)=\frac{2e^z}{z^3}\,b(z).
$$

It is negative for $0<z<z^*$ and positive for $z>z^*$. At $z^*$,

$$
g''(z^*)=\frac{2e^{z^*}}{(z^*)^3}\left(\frac12-e^{-z^*}\right)>0 .
$$

See [Optimal resetting rate for the Brownian mean search time formula](brownian-resetting-optimal-rate-transcendental-equation.md) for the minimum of the mean search time formula that corresponds to $z^*$.

## Remarks

The equation $z/2=1-e^{-z}$ also has the root $z=0$, which is not a resetting parameter $z>0$. From the sign of $g'$, the restriction of $g$ to $(0,\infty)$ has a unique minimum, at $z^*$. This paragraph is not part of the formal statement.

## Sources

- M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*, Phys. Rev. Lett. 106 (2011), 160601, [APS](https://doi.org/10.1103/PhysRevLett.106.160601).
- M. R. Evans, S. N. Majumdar, and G. Schehr, *Stochastic resetting and applications*, J. Phys. A: Math. Theor. 53 (2020), 193001, Section 3.3, [IOP](https://doi.org/10.1088/1751-8121/ab7cfe).
