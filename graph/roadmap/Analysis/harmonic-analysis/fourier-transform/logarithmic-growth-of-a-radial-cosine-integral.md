# Logarithmic growth of a radial cosine integral in the plane

Let $\chi:\mathbb R^2\to\mathbb R$ be smooth, compactly supported and
radial, with $\chi=1$ on a neighbourhood of zero. For $z\in\mathbb R^2$ put

$$
J(z)=\int_{\mathbb R^2}\chi(\xi)\frac{1-\cos(z\cdot\xi)}{|\xi|^2}\,d\xi,
$$

setting the integrand to zero at the origin. This integral is absolutely
convergent. There is a real constant $c_\chi$ such that

$$
J(z)=2\pi\log|z|+c_\chi+O(|z|^{-2})\qquad(|z|\to\infty).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Lebesgue measure on $\mathbb R^n$](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The successive derivative criterion](../../calculus-in-normed-spaces/smooth-maps/higher-differentiability-in-normed-spaces/the-successive-derivative-criterion.md)
- [Complex cosine on the real axis](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md)
- [Real logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Eventual domination by one constant](../../asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md): the constant in the error bound is independent of direction.

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): $1-\cos t=O(t^2)$ at zero.
- [Complex derivative of cosine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-cosine.md)
- [Complex derivative of sine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md)
- [Complex sine on the real axis](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Lebesgue measure of a half-open box](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md)
- [Constant functions are integrable on a finite measure space](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [A global big-O bound preserves integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md)
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): rotate the frequency onto the first axis and dilate the integration variable.
- [Bochner integral of a difference](../real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integrating-a-difference.md)
- [The radial factor in the plane integral](../../real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Integral affine reciprocal](../../real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-affine-reciprocal.md): integrate $1/r$ between positive radii.
- [Real logarithm of a quotient](../../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/log-ratio-eq-log-sub-log.md)
- [Regularity of a composite](../../calculus-in-normed-spaces/smooth-maps/composition-of-smooth-maps/regularity-of-a-composite.md): control dilations of the cutoff.
- [Derivative of a product of functions with values in a normed algebra](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Derivative of a pointwise reciprocal](../../../Physics/physical-cosmology/binary-pulsar-timing/derivative-of-a-pointwise-reciprocal.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)
- [Continuous maps on a compact space are bounded](../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md): bound the second derivatives on a fixed compact annulus uniformly in scale.
- [Cosine of a complex sum](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/cosine-of-a-complex-sum.md): a half-period shift reverses the cosine.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): estimate second differences of the annular amplitude.
- [Norm of an integral under a constant bound](../real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-norm-under-a-constant-bound.md)
- [Geometrically bounded steps give a Cauchy sequence](../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometrically-bounded-steps-give-a-cauchy-sequence.md): apply to the logarithmically corrected values at powers of two.
- [Cauchy criterion for convergence on the real line](../../sequences-and-series/limits-of-real-sequences/cauchy-convergence.md)
- [Closed form of a finite geometric sum](../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): use $|z\cdot\xi|\le |z|\,|\xi|$.
- [Almost everywhere strong measurability on a measurable set of continuity](../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/ae-strong-measurability-on-a-set-of-continuity.md): restrict to the complement of the exceptional points.
- [Lebesgue measure of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): a singleton has length zero.
- [Outer measure of a Cartesian rectangle](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md)
- [Equality of unit-circle exponentials](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md): $e^{i\pi}$ has square one and is not one, hence is $-1$.
- [Modulus of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Addition law for the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Complex exponential in real coordinates](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Locally polynomial maps have all differentiability orders](../../calculus-in-normed-spaces/smooth-maps/smoothness-of-polynomial-maps/locally-polynomial-maps-have-all-differentiabili.md)

## Expansion

For $1\le s\le2$, compare $J(s z)$ and $J(z)$ after scaling. Obtain a uniform error for this difference before summing over dyadic scales.

## Sources

Derived by dilation, polar integration and second differences away from the origin.
