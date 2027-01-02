# Inverse-square decay of planar Fourier coefficients at an isolated singularity

Let $f:\mathbb R^2\to\mathbb C$ be bounded and $2\pi$-periodic in each
coordinate. Assume it is $C^3$ off $\xi_0+2\pi\mathbb Z^2$. Write $d(\xi)$
for the Euclidean distance to this set. Suppose that for some $C$,

$$
|\partial_j^k f(\xi)|\le C d(\xi)^{-k}
\quad (d(\xi)>0,\ j=1,2,\ k=1,2,3).
$$

For $z\in\mathbb Z^2$ the normalized coefficients satisfy

$$
\frac{1}{(2\pi)^2}\int_{[-\pi,\pi]^2}f(\xi)e^{-i z\cdot\xi}\,d\xi
=O(|z|^{-2})\qquad (|z|\to\infty).
$$

No limit of $f$ at the exceptional point is required.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Lebesgue measure on $\mathbb R^n$](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The successive derivative criterion](../../../calculus-in-normed-spaces/smooth-maps/higher-differentiability-in-normed-spaces/the-successive-derivative-criterion.md)
- [Integration against a torus character](fourier-coefficients-on-a-product-of-circles/integration-against-a-torus-character.md): rescale each coordinate by $2\pi$ to pass from unit periods to angular coordinates.
- [Eventual domination by one constant](../../../asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md): the constant in the error bound is independent of direction.

## Proof depends on

- [Equality of unit-circle exponentials](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md): the phase is periodic for integer frequencies.
- [Addition law for the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Modulus of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): translate in one coordinate, wrapping the pieces of the fundamental square by whole periods.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): apply three times to real and imaginary parts along the selected coordinate.
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md): the distance decreases by at most the length of a shift.
- [Lebesgue measure of a half-open box](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md)
- [Constant functions are integrable on a finite measure space](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [A global big-O bound preserves integrability](../../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Norm of an integral under a constant bound](../../real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-norm-under-a-constant-bound.md): estimate the inner disk and each outer annulus by area times a uniform bound.
- [Closed form of a finite geometric sum](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md): sum the resulting geometric bounds over the annuli.
- [Lebesgue measure of a closed interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): a singleton has length zero.
- [Outer measure of a Cartesian rectangle](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md)
- [Almost everywhere strong measurability on a measurable set of continuity](../../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/ae-strong-measurability-on-a-set-of-continuity.md): restrict to the complement of the exceptional points.
- [Bochner integral under almost everywhere equality](../../real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-unchanged-by-null-modification.md)
- [Bochner integral of a difference](../../real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integrating-a-difference.md)

## Expansion

Shift by half a wavelength in a coordinate of largest frequency. Bound the third difference separately within six shift lengths of the singularity and on the remaining dyadic annuli.

## Sources

Derived from translation of a periodic integral and the mean value theorem.
