# Euler’s limit for gamma in the right half-plane

For $\operatorname{Re}s>0$, let $\Gamma(s)=\int_0^\infty e^{-x}x^{s-1}\,dx$. Then

$$
\Gamma(s)=\lim_{n\to\infty}\frac{n!\,n^{s}}{s(s+1)\cdots(s+n)},
\qquad n^s=\exp(s\log n).
$$

Here $n$ runs through the positive integers.

## Remarks

The exponent uses the [real logarithm](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) of a positive integer.

## Proof sketch

The [finite integrals](finite-integral-approximation-to-the-gamma-function.md) tend to the gamma integral. Each integral [equals the stated finite product quotient](finite-product-evaluation-of-the-gamma-approximants.md).

## Sources

- Dan Romik, *Complex Analysis Lecture Notes*, MAT 205A, revision of May 14, 2020, §14, Corollary 10, printed p. 43, following Lemmas 6–7, pp. 42–43.
