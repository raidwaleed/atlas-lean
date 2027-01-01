# Gaussian integration by closed-ball averages

Let $n\ge 1$ be an integer. Write $D_r=\{u\in\mathbb R^n:|u|\le r\}$ for the closed
Euclidean ball of radius $r$ about zero and $|D_r|$ for its Lebesgue volume. For
$0<s<1$ put

$$
r(s)=\sqrt{-2\log s},\qquad w_n(s)=(2\pi)^{-n/2}|D_{r(s)}|.
$$

Integration against the standard Gaussian is a mixture of averages on these balls:
for every Lebesgue measurable $h:\mathbb R^n\to[0,\infty]$,

$$
(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-|u|^2/2}h(u)\,du
=\int_{(0,1)}w_n(s)\left(\frac{1}{|D_{r(s)}|}\int_{D_{r(s)}}h(u)\,du\right)ds.
$$

The equality allows infinite integrals. For $h=1$ it gives $\int_{(0,1)}w_n(s)\,ds=1$.

## Depends on

- [Real $n$-space with the Euclidean norm](../radial-sobolev-embedding/rn.md)
- [Euclidean volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Real logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Positive volume of Euclidean open balls](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/densities-of-euclidean-sets/positive-volume-of-euclidean-open-balls.md) and [Lebesgue measure of a half-open box](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md), to bound each ball volume away from zero and infinity for a fixed height.
- [Regularity of the real exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/cont-diff-exp.md) and strict increase of the exponential, for the measurable region $0<s\le e^{-|u|^2/2}$.
- [Lebesgue measure of a half-open interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md) and [integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md), for integration in the height variable.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for the nonnegative integrand on that region.
- [Measurability of a parameter-dependent kernel integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md), with constant kernel given by Lebesgue measure, for the ball integrals as functions of height.
- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md), at frequency zero with $b=1/2$, for normalization.

## Expansion

State the analogous mixture for any nonnegative integrable radial profile with closed balls as its positive superlevel sets.

## Sources

The identity is derived here.
