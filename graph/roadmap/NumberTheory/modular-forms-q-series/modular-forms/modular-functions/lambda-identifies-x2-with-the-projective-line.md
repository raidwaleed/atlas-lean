# The modular lambda function identifies $X(2)$ with the projective line

For $\tau$ in the upper half-plane $\mathbb H$ let $\wp_\tau$ be the [Weierstrass function](../../../../Analysis/special-functions/elliptic-functions/values-of-the-weierstrass-function/elliptic-lattice-sums-and-normalization/weierstrass-p-function.md) of the lattice $\mathbb Z+\mathbb Z\tau$, and let

$$
e_1=\wp_\tau\bigl(\tfrac12\bigr),\qquad e_2=\wp_\tau\bigl(\tfrac\tau2\bigr),\qquad e_3=\wp_\tau\bigl(\tfrac{1+\tau}2\bigr).
$$

The *modular lambda function* is

$$
\lambda(\tau)=\frac{e_3-e_2}{e_1-e_2}\qquad(\tau\in\mathbb H).
$$

1. $\lambda$ is holomorphic on $\mathbb H$ and does not take the values $0$ and $1$. It is invariant under $\Gamma(2)$, and

    $$
    \lambda(\tau+1)=\frac{\lambda(\tau)}{\lambda(\tau)-1},\qquad\lambda\bigl(-\tfrac1\tau\bigr)=1-\lambda(\tau).
    $$

2. $\lambda(\tau)=16h+O(h^2)$ with $h=e^{\pi i\tau}$, as the imaginary part of $\tau$ tends to $\infty$.
3. $\lambda$ induces a biholomorphic map from the compact Riemann surface [$X(2)$](../../../../AlgebraicGeometry/algebraic-curves/javanpeykar-s-bound-for-belyi-curves/modular-curve-x2-and-its-cusp-discs.md) to $\mathbb P^1(\mathbb C)$, with

    $$
    \lambda(\infty)=0,\qquad\lambda(0)=1,\qquad\lambda(1)=\infty .
    $$

    So it maps $Y(2)=\Gamma(2)\backslash\mathbb H$ onto $\mathbb P^1(\mathbb C)\setminus\{0,1,\infty\}$.

## Depends on

- [The Weierstrass $\wp$ function](../../../../Analysis/special-functions/elliptic-functions/values-of-the-weierstrass-function/elliptic-lattice-sums-and-normalization/weierstrass-p-function.md)
- [The modular curve $X(2)$ and its cusp discs](../../../../AlgebraicGeometry/algebraic-curves/javanpeykar-s-bound-for-belyi-curves/modular-curve-x2-and-its-cusp-discs.md)

## Proof depends on

- [The values of $\wp$ at the half periods are distinct](../../../../Analysis/special-functions/elliptic-functions/the-half-period-values-and-the-discriminant-of-a/weierstrass-p-half-periods-ne.md)
- [Homothety covariance of the Weierstrass ℘-function](../../../../Analysis/special-functions/elliptic-functions/homothetic-complex-period-lattices/weierstrass-p-scale.md), for item 1
- [Partial fraction expansion of $\pi^2/\sin^2(\pi u)$](../../../../Analysis/sequences-and-series/trigonometric-and-harmonic-series/tsum-one-div-add-int-sq-eq-pi-sq-div-sin.md), with the [identity theorem](../../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md) for complex $u$, for item 2
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../Analysis/complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md), for the series of the half-period values as the lattice varies, and for the partial fraction series off the integers
- [Riemann's theorem on removable singularities](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md)
- [Degree of a holomorphic map](../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/degree.md) and [Degree one and biholomorphisms](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/multiplicity-and-ramification-of-holomorphic-map/degree-eq-one-iff.md), for item 3

## Expansion

- Source check: compare the normalization of $\lambda$ and its values at the cusps with the two sources below.
- A good expansion gives a page to items 1 and 2.

## Sources

- L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw-Hill, 1979, Chapter 7, Section 3.4, for the modular function $\lambda$ and its transformations.
- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §4.4, p. 119, for the isomorphism of $X(2)$ with the projective line.
