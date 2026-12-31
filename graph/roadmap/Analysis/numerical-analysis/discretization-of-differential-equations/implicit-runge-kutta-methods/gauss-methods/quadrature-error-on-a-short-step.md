# Quadrature error on a short step

Let $p\ge1$ be an integer. Suppose the nodes $c_i\in[0,1]$ and real weights $b_i$ of a finite quadrature rule integrate every polynomial of degree at most $p-1$ exactly on $[0,1]$ with weight one. Let $h>0$, $a\in\mathbb R$ and $g:[a,a+h]\to\mathbb R$ be $C^p$, with $|g^{(p)}|\le M$ on this interval. Then

$$\left|\int_a^{a+h}g(t)\,dt-h\sum_i b_i g(a+c_i h)\right|
\le \frac{M h^{p+1}}{p!}\left(1+\sum_i |b_i|\right).$$

The function may depend on $h$; only the bound on its derivative of order $p$ needs to be uniform to obtain a uniform error constant.

## Depends on

- [Quadrature rule](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/quadrature-rule.md)
- [Exactness of a quadrature rule](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/weight-functions-and-exactness/exactness-of-a-quadrature-rule.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): take the polynomial of degree at most $p-1$ at $a$.
- [Interval substitution with a nonnegative derivative](../../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/interval-substitution-with-nonnegative-derivative.md): use $t=a+hx$ for the polynomial part.
- [Norm of an integral under a constant bound](../../../../harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-norm-under-a-constant-bound.md)
- [Lebesgue measure of a half-open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)

## Expansion

Subtract the Taylor polynomial and bound the remainder at the nodes and throughout the interval. Keep absolute values on the weights, which may have either sign.

## Sources

Derived here from the linked results.
