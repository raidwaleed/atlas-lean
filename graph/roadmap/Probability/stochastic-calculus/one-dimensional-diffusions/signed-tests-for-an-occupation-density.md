# Signed tests for an occupation density

Let $I$ be an open real interval and $(\Omega,\mathcal F,P)$ a probability
space. For each $\omega$ let $X_t(\omega)$ be a measurable path in $I$
for $0\le t<\tau(\omega)$, where $\tau$ is a random time in $[0,\infty]$.
Let $w:I\to[0,\infty)$ be Borel measurable. Suppose that for every
nonnegative Borel function $g:I\to[0,\infty)$ the integral

$$
A_g(\omega)=\int_{[0,\tau(\omega))}g(X_t(\omega))\,dt
$$

is a measurable extended nonnegative random variable satisfying

$$
\mathbb E A_g=\int_I w(y)g(y)\,dy.
$$

For a Borel function $f:I\to\mathbb R$ such that
$\int_I w(y)|f(y)|\,dy<\infty$, the time integral of $f(X_t)$ is
absolutely convergent almost surely. Its value $A_f$, taken to be zero
on the exceptional set where absolute convergence fails, is integrable and

$$
\mathbb E A_f=\int_I w(y)f(y)\,dy.
$$

The empty time interval contributes zero. No finite mean lifetime is assumed.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Using the restricted measure](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-on-a-set/using-the-restricted-measure.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Composition of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Continuity of the ring operations in the order topology](../../../Topology/topological-rings-fields/the-order-topology-makes-a-linearly-ordered-fiel/continuity-of-the-ring-operations-in-the-order-t.md)
- [Joint measurability of continuous subtraction](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/continuous-subtraction-is-jointly-measurable.md)
- [Pointwise difference of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/difference.md)
- [Joint measurability of continuous multiplication](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/continuous-multiplication-is-jointly-measurable.md)
- [Pointwise product of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md)
- [Measurability of the nonnegative part with extended values](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/measurable-nonnegative-part.md): use $f$ and $-f$.
- [Real values of an extended nonnegative measurable function](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-real-values-of-extended-nonnegative-functions.md): pass back to real values for $f^+$ and $f^-$ and for the two occupations.
- [Testing measurability on open upper rays](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/upper-rays.md): for $c\ge 0$, the set $\{|f|>c\}$ is the union of $\{f>c\}$ and $\{f<-c\}$.
- [Measurability of strict lower rays](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/measurable-strict-lower-rays.md): the event $A_{|f|}<\infty$ is measurable.
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): each part is bounded by $|f|$.
- [A nonnegative function with finite integral is finite almost everywhere](../../concentration-inequalities/markov-s-inequality/ae-lt-top.md): apply to $A_{|f|}$.
- [Integrability of the real projection of a nonnegative function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/integrability-of-the-real-projection-of-a-nonnegative-function.md): apply to each nonnegative occupation and to the two weighted parts.
- [Integrating the real projection of a nonnegative function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrating-the-real-projection-of-a-nonnegative-function.md): the finite expectation of each occupation is unchanged when passing to real values.
- [Real integral from the two nonnegative parts](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/real-integral-from-two-nonnegative-integrals.md): use the two parts both in time and in space.
- [Integrability of a constant left multiple](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-const-mul.md)
- [The sum of two integrable functions is integrable](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-add.md): write subtraction as addition after multiplication by minus one.
- [Bochner integral of a difference](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integrating-a-difference.md)
- [Bochner integral under almost everywhere equality](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-unchanged-by-null-modification.md)
- [Pasting two measurable maps on a measurable set](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md)
- [Almost-everywhere equality in the lower integral](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/almost-everywhere-equality-in-the-lower-integral.md): setting both occupations to zero on a common null event preserves their nonnegative integrals.

## Expansion

Apply the nonnegative identity to $|f|$ before subtracting the occupations
of the two parts. Keep the common exceptional set explicit when defining
the signed random variable.

## Sources

Derived from the nonnegative identity in the hypotheses by decomposition
into positive and negative parts.
