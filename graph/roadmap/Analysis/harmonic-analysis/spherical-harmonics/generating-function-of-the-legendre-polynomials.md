# Generating function of the Legendre polynomials and the Newton kernel

Let $P_n$, $n\ge0$, be the [Legendre polynomials](../../operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/associated-legendre-functions-on-the-interval.md). For $-1\le z\le1$ and $-1<t<1$

$$
\sum_{n=0}^\infty t^nP_n(z)=\frac1{\sqrt{1-2tz+t^2}},
$$

and the series converges absolutely, with $|t^nP_n(z)|\le|t|^n$. So for $x=\rho w$ with $\rho>0$ and $|w|=1$, and for $y\in\mathbb R^3$ with $|y|<\rho$,

$$
\frac1{|x-y|}=\sum_{n=0}^\infty\frac{H_n(y)}{\rho^{n+1}},
$$

where $H_n$ is the [solid zonal harmonic](circle-integral-for-solid-zonal-harmonics.md) of degree $n$ with axis $w$. The series converges uniformly for $|y|\le b$ if $b<\rho$.

## Depends on

- [Associated Legendre functions on the interval](../../operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/associated-legendre-functions-on-the-interval.md), for the Legendre polynomial $P_n$ of order zero
- [Circle integral for solid zonal harmonics](circle-integral-for-solid-zonal-harmonics.md)

## Proof depends on

- [Circle integral for solid zonal harmonics](circle-integral-for-solid-zonal-harmonics.md), also for $P_n$ itself
- [The Weierstrass bound for an indexed family](../../sequences-and-series/convergence/uniform-convergence/uniform-convergence-from-a-summable-majorant/the-weierstrass-bound-for-an-indexed-family.md), for the summation under the integral and for the uniform convergence on the balls $|y|\le b$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
