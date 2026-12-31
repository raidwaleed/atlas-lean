# Values of the Hurwitz zeta function at nonpositive integers

Let $a > 0$ be a real number, and let $\zeta(s, a)$ be the Hurwitz zeta function: it is $\sum_{n \ge 0} (n + a)^{-s}$ for $\operatorname{Re} s > 1$, and it is continued meromorphically to $\mathbb{C}$, where its only pole is at $s = 1$. Let $B_0(x), B_1(x), \dots$ be the Bernoulli polynomials, defined by

$$
\frac{t e^{xt}}{e^t - 1} = \sum_{n=0}^{\infty} B_n(x) \frac{t^n}{n!} .
$$

Then for every integer $m \ge 0$

$$
\zeta(-m, a) = - \frac{B_{m+1}(a)}{m + 1} .
$$

## Expansion

For $\operatorname{Re} s > 1$ the product $\Gamma(s)\, \zeta(s, a)$ is the integral of $t^{s-1} e^{-at} / (1 - e^{-t})$ over $(0, \infty)$. For $0 < t < 2\pi$ one has $e^{-at} / (1 - e^{-t}) = \sum_{n \ge 0} B_n(1 - a)\, t^{n-1} / n!$. The integral from $1$ to $\infty$ is an entire function of $s$, and the integral from $0$ to $1$ is the sum of the terms $B_n(1 - a) / (n!\, (s + n - 1))$. So the continuation of $\Gamma(s)\, \zeta(s, a)$ differs from $B_{m+1}(1 - a) / ((m + 1)!\, (s + m))$ by a function that is holomorphic near $s = -m$. The residue of $\Gamma$ at $-m$ is $(-1)^m / m!$, so $\zeta(-m, a) = (-1)^m B_{m+1}(1 - a) / (m + 1)$, and $B_{m+1}(1 - a) = (-1)^{m+1} B_{m+1}(a)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Apostol's book for the values of the Hurwitz zeta function at the nonpositive integers, compare the statement and the range of $a$ with it and give the place.

## Depends on

- [Lerch's formula for the Hurwitz zeta function at $s = 0$](../dirichlet-l-functions/lerch-formula-hurwitz-zeta.md), for the Hurwitz zeta function and its continuation

## Proof depends on

- [Integral representation of the Lerch transcendent](integral-for-the-lerch-transcendent.md), for $z = 1$
- [Residues of gamma at the nonpositive integers](../../../Analysis/special-functions/gamma-function/meromorphic-continuation-of-the-gamma-function/residues-of-gamma-at-the-nonpositive-integers.md)
- [A dominated series of holomorphic functions is holomorphic](../../../Analysis/complex-analysis/cauchy-theory/holomorphic-sum-of-dominated-series.md)

## Related topics

- [Riemann zeta values at non-positive integers via Bernoulli numbers](../special-values-of-l-functions/riemann-zeta-deligne-capstone/riemann-zeta-negative-integers-bernoulli.md)
- [Bernoulli and zeta expansions of Berndt's $\varphi_r$ on $(-1, 0)$](../../../Analysis/special-functions/bernoulli-polylog-clausen/berndt-s-power-difference-function/ramanujan-part1-ch7-entry8-phi.md)

## Sources

- T. M. Apostol, *Introduction to Analytic Number Theory*, Undergraduate Texts in Mathematics, Springer, 1976 (not read; unverified).
