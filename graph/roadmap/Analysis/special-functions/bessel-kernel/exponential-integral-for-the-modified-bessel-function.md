# Exponential integral for the modified Bessel function $K_\nu$

For real $\nu$ and $x>0$, use the normalization of the modified Bessel function of the second kind given by

$$
K_\nu(x)=\int_0^\infty e^{-x\cosh s}\cosh(\nu s)\,ds.
$$

Then the following integral converges and gives the same function:

$$
K_\nu(x)=\frac12\left(\frac{x}{2}\right)^\nu\int_0^\infty t^{-\nu-1}\exp\!\left(-t-\frac{x^2}{4t}\right)\,dt.
$$

## Depends on

- [Asymptotics of the modified Bessel kernel](../../operator-theory/integral-and-multiplication/free-laplacian/modified-bessel-k-asymptotics-and-continuation.md): the integral defining $K_\nu$ on the right half-plane.
- [Complex hyperbolic cosine](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md): its restriction to real arguments.
- [Real power of a real number](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): positive bases.
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Integrability of the Bessel integrand](integrable-on-exp-neg-mul-add-inv-mul-cp.md): order $-\nu$.
- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md)
- [Derivative of the real exponential](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md)
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)

## Sources

- [F. W. J. Olver and L. C. Maximon, *Bessel Functions* (NIST Digital Library of Mathematical Functions, release 1.2.9, 15 December 2026, §10.32(i), (10.32.9) and (10.32.10))][olverMaximonDLMF102026v129], restricted to positive arguments and real orders.

[olverMaximonDLMF102026v129]: https://dlmf.nist.gov/10.32
