# Mehler's formula for the probabilists' Hermite polynomials

For every integer $n \ge 0$ let $\mathrm{He}_n$ be the [probabilists' Hermite polynomial](hermite-polynomials-and-gaussian-derivatives/probabilists-hermite.md), so that $\mathrm{He}_0 = 1$ and $\mathrm{He}_{n+1} = X\, \mathrm{He}_n - \mathrm{He}_n'$. Then for all real numbers $x$, $y$ and $t$ with $|t| < 1$

$$
\sum_{n=0}^{\infty} \frac{t^n}{n!}\, \mathrm{He}_n(x)\, \mathrm{He}_n(y) = \frac{1}{\sqrt{1 - t^2}} \exp\Bigl( \frac{2 t x y - t^2 (x^2 + y^2)}{2 (1 - t^2)} \Bigr),
$$

and the series converges absolutely.

## Expansion

By induction $\mathrm{He}_n' = n\, \mathrm{He}_{n-1}$ for all integers $n \ge 1$, so $\mathrm{He}_{n+1} = X\, \mathrm{He}_n - n\, \mathrm{He}_{n-1}$. Fix $x$ and $y$, let $a_n = \mathrm{He}_n(x)$ and $b_n = \mathrm{He}_n(y)$, and consider the formal power series in $t$

$$
S = \sum_{n=0}^{\infty} a_n b_n \frac{t^n}{n!}, \qquad P = \sum_{n=0}^{\infty} a_{n+1} b_n \frac{t^n}{n!}, \qquad Q = \sum_{n=0}^{\infty} a_n b_{n+1} \frac{t^n}{n!}.
$$

The recurrence gives $P = xS - tQ$ and $Q = yS - tP$, and so $(1 - t^2)\, Q = (y - tx)\, S$. Using it twice in the derivative $S'$, whose coefficients are the $a_{n+1} b_{n+1} / n!$, one gets $S' = xQ - t\,(yQ - tS' - S)$. So

$$
(1 - t^2)\, S' = \Bigl( \frac{(x - ty)(y - tx)}{1 - t^2} + t \Bigr) S .
$$

The right-hand side of the formula is a power series in $t$ that satisfies the same differential equation, and both series begin with $1$. The equation determines the coefficients one after the other, so the two series are equal. As a function of a complex variable $t$ the right-hand side is holomorphic for $|t| < 1$, so its power series converges absolutely there. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Szegő's book for the formula of Mehler, translate it from the physicists' to the probabilists' Hermite polynomials, compare the statement with it and give the place.

## Depends on

- [The probabilists’ Hermite polynomials](hermite-polynomials-and-gaussian-derivatives/probabilists-hermite.md), for $\mathrm{He}_n$

## Proof depends on

- [Holomorphic function](../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md), for the right-hand side as a function of $t$
- [Taylor series of a holomorphic function on an open disc](../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/taylor-series-on-open-disc.md), for the convergence of its power series

## Related topics

- [Gaussian Hermite inner-product identity](../../ComputerScience/machine-learning/neural-networks/feature-learning-single-and-multi-index/hermite-gaussian-inner-product-identity.md)
- [Derivative of Gaussian smoothing along the Mehler curve](../../Analysis/partial-differential-equations/parabolic-equations/gaussian-smoothing/has-deriv-at-heat-mehler.md)

## Sources

- G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society Colloquium Publications 23, 1975 (not read; unverified).
