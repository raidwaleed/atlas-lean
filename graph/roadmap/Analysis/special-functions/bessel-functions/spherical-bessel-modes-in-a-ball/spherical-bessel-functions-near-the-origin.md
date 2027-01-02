# Spherical Bessel functions near the origin

Let $\ell\ge0$ be an integer. For $s>0$ let $j_\ell(s)$ be the regular spherical Bessel function, and let

$$
y_\ell(s)=-(-s)^\ell\left(\frac1s\frac{d}{ds}\right)^{\!\ell}\frac{\cos s}{s}
$$

be the spherical Bessel function of the second kind. Write $(2m-1)!!=1\cdot3\cdots(2m-1)$ for $m\ge1$, and $(-1)!!=1$. Then

$$
\lim_{s\downarrow0}s^{-\ell}j_\ell(s)=\frac1{(2\ell+1)!!},\qquad
\lim_{s\downarrow0}s^{\ell+1}y_\ell(s)=-(2\ell-1)!!.
$$

In particular $j_\ell$ is bounded near $0$ and $y_\ell$ is not.

## Depends on

- [Regular spherical Bessel profile of integer order](regular-spherical-bessel-profile-of-integer-order.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Rayleigh's formula for the regular spherical Bessel function](rayleigh-formula-for-the-regular-spherical-bessel-function.md): it matches $j_\ell$ with the first-kind function of the solution pair.
- [Origin normalization of the entire free radial solution](../energy-normalized-free-radial-solutions/origin-normalization-of-the-entire-free-radial-solution.md): at energy $1$, the limit for $j_\ell$.
- [Maclaurin series of the complex cosine](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/singularities-of-elementary-quotients-at-zero/maclaurin-series-of-complex-cosine.md): the limit for $y_\ell$.
- [Real power series differentiated term by term](../../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/differentiable-at-and-has-sum-real-deriv.md)

## Sources

- NIST Digital Library of Mathematical Functions, release 1.2.9 of 2026-12-15, §10.52(i), (10.52.1) and (10.52.2), for the two limits, <https://dlmf.nist.gov/10.52>; §10.49(iii), (10.49.14), for the formula for $y_\ell$, <https://dlmf.nist.gov/10.49>.
