# Fourier representation of the square-lattice potential kernel

Let $S_0=0$ and let the walk on $\mathbb Z^2$ have independent steps
uniform on $\{(1,0),(-1,0),(0,1),(0,-1)\}$. For $z\in\mathbb Z^2$ set

$$
g(z)=-\frac{1}{4\pi^2}\int_{[-\pi,\pi]^2}
\frac{1-\cos(z\cdot\xi)}{4-2\cos\xi_1-2\cos\xi_2}\,d\xi,
$$

using zero for the integrand at zero. The integral is absolutely convergent,
and the ordinary partial sums satisfy

$$
\lim_{M\to\infty}\sum_{n=0}^M
\bigl(\mathbb P(S_n=0)-\mathbb P(S_n=z)\bigr)=-4g(z).
$$

With the positive graph Laplacian this normalization gives
$4g(z)-\sum_{|e|=1}g(z+e)=\mathbf 1_{\{z=0\}}$, where $e\in\mathbb Z^2$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Lebesgue measure on $\mathbb R^n$](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Even-time return probability on the square lattice](../../random-walks/recurrence-and-walks-on-graphs-and-groups/simple-random-walk-return-sums/plane-return-even.md): use the walk convention in the statement, not the return formula.
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [The uniform distribution on a finite set](../../random-walks/recurrence-and-walks-on-graphs-and-groups/random-walks-on-finite-groups/uniform.md)
- [Complex cosine on the real axis](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md)
- [Integration against a torus character](../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-on-a-product-of-circles/integration-against-a-torus-character.md): rescale each coordinate by $2\pi$ to pass from unit periods to angular coordinates.
- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md): the positive stencil with $2\varepsilon=1$.

## Proof depends on

- [Regular part of the inverse square-lattice symbol](regular-part-of-the-inverse-square-lattice-symbol.md): near zero, $1/D=1/|\xi|^2+O(1)$.
- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Complex derivative of cosine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-cosine.md)
- [Complex derivative of sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md)
- [Complex sine on the real axis](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Complex cosine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md): pair opposite steps.
- [Addition law for the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Equality of unit-circle exponentials](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md)
- [Fourier coefficients of a Fourier monomial on the 2-torus](../../../Analysis/harmonic-analysis/fourier-series/brezis-gallou-t-inequality-on-the-two-dimensiona/fourier-coefficients-and-the-lowest-shell-witnes/m-fourier-coeff-monomial.md): extract the probability at each site from the finite expansion of the walk polynomial.
- [Normalized torus integral on a fundamental box](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/integrals-of-periodic-functions/integral-pi-ico-comp-coe.md)
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Bochner integral of a difference](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integrating-a-difference.md)
- [Closed form of a finite geometric sum](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md): sum the powers of the one-step multiplier.
- [When powers in an ordered field tend to zero](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-pow-at-top-nhds-zero-iff.md)
- [Lebesgue measure of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): singletons have length zero.
- [Outer measure of a Cartesian rectangle](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md)
- [Lebesgue measure of a half-open box](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md)
- [Constant functions are integrable on a finite measure space](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [A global big-O bound preserves integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): pass to the limit of the finite sums, not a sum of absolute values.
- [Cosine of a complex sum](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/cosine-of-a-complex-sum.md)
- [Cosine of a complex difference](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/cosine-of-a-complex-difference.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): use $|z\cdot\xi|\le |z|\,|\xi|$.
- [Almost everywhere strong measurability on a measurable set of continuity](../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/ae-strong-measurability-on-a-set-of-continuity.md): restrict to the complement of the exceptional points.
- [Passing a continuous linear map through a Bochner integral](../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [Complex exponential in real coordinates](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Bochner integral under almost everywhere equality](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-unchanged-by-null-modification.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)
- [Continuous maps on a compact space are bounded](../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)

## Expansion

Use the character expansion at each finite walk length and a common integrable majorant. Account for the corner frequencies at which the multiplier is $-1$.

## Sources

Derived from the four equally likely steps and orthogonality on the two-dimensional torus.
