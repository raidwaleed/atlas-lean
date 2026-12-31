# Rayleigh's formula for the regular spherical Bessel function

For every integer $\ell\ge0$ and every $s>0$, the regular spherical Bessel function $j_\ell(s)=\sqrt{\pi/(2s)}\,J_{\ell+1/2}(s)$ satisfies

$$
j_\ell(s)=(-s)^\ell\left(\frac1s\frac{d}{ds}\right)^{\!\ell}\frac{\sin s}{s}.
$$

The operator $\frac1s\frac{d}{ds}$ differentiates and then divides by $s$, and it is applied $\ell$ times.

## Depends on

- [Regular spherical Bessel profile of integer order](regular-spherical-bessel-profile-of-integer-order.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Bessel function of the first kind](../bessel-j.md): the series of $J_{\ell+1/2}$.
- [The Gamma function at $r + \tfrac12$ and at $\tfrac12 - r$](../../../sequences-and-series/trigonometric-and-harmonic-series/series-from-n-rlund-s-digamma-identity/gamma-add-half-and-gamma-half-sub-nat.md): the coefficients of that series.
- [Maclaurin series of the complex sine](../../../sequences-and-series/trigonometric-and-harmonic-series/maclaurin-series-of-the-complex-sine.md)
- [Real power series differentiated term by term](../../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/differentiable-at-and-has-sum-real-deriv.md)

## Sources

- NIST Digital Library of Mathematical Functions, release 1.2.9 of 2026-12-15, §10.49(iii), (10.49.14), for the formula, <https://dlmf.nist.gov/10.49>; §10.47(ii), (10.47.3), for the normalization of $j_\ell$, <https://dlmf.nist.gov/10.47>.
