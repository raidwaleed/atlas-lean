# A consumer that returns to its density has mean per capita growth rate zero

Let $T>0$, let $R:[0,T]\to\mathbb R^k$ be continuous, let $g:\mathbb R^k\to\mathbb R$ be continuous, and let $x:[0,T]\to(0,\infty)$ be the density of a [consumer with the per capita growth rate $g$](limiting-factors-and-consumer-growth.md), that is, $x$ is differentiable and $\dot x(t)=x(t)g(R(t))$ for all $t$. Then

$$
\frac1T\int_0^Tg(R(t))\,dt=\frac1T\ln\frac{x(T)}{x(0)} .
$$

So $x(T)=x(0)$ if and only if the mean of $g(R(t))$ over $[0,T]$ is $0$. In the affine case $g(R)=b\cdot R-m$ with $b\in\mathbb R^k$ and $m\in\mathbb R$ this means

$$
b\cdot\overline R=m,\qquad \overline R=\frac1T\int_0^TR(t)\,dt .
$$

Neither $R$ nor the densities of other consumers need to return to their values at $t=0$. For a rate that is not affine, the mean of $g(R(t))$ is in general different from $g(\overline R)$, so the condition is then not an equation for the mean factor levels.

## Depends on

- [Consumer growth through shared limiting factors](limiting-factors-and-consumer-growth.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md), for the function $\ln x$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- R. A. Armstrong and R. McGehee, Competitive exclusion, Am. Nat. 115 (1980), 151–170, Appendix B, p. 166, <https://doi.org/10.1086/283553> (not read; unverified): background, for the balance for one resource.
- The statement in this form and its proof are derived here.
