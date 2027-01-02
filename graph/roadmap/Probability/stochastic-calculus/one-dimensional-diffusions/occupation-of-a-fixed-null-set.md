# Occupation of a fixed null set

Let $(\Omega,\mathcal F,P)$ be a probability space. For each $\omega$ let
$t\mapsto X_t(\omega)$ be a measurable path in an open real interval $I$
on $[0,\tau(\omega))$, where $0\le\tau(\omega)\le\infty$. Fix a Borel
set $N\subseteq I$ of Lebesgue measure zero. Suppose

$$
A_N(\omega)=\int_{[0,\tau(\omega))}\mathbf 1_N(X_t(\omega))\,dt
$$

is measurable and for some Borel $w:I\to[0,\infty)$ satisfies

$$
\mathbb E A_N=\int_I w(y)\mathbf 1_N(y)\,dy.
$$

Then $\mathbb E A_N=0$. With probability one, the times before $\tau$
at which the path lies in $N$ form a Lebesgue null set. On that same
event, any two nonnegative Borel functions on $I$ agreeing off $N$ have
equal time integrals along the path, possibly both infinite. The event
may depend on $N$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The measure restricted to a subset](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Measurability of a constant indicator](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/constant-indicator.md): the indicator takes the values zero and one.
- [Almost-everywhere equality in the lower integral](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/almost-everywhere-equality-in-the-lower-integral.md): first discard the spatial null set, then the set of times spent in it.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): apply to the measurable occupation on the probability space.
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the time integral is the measure of the preimage of the fixed set.
- [Composition of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)

## Expansion

Use the single event $A_N=0$ for all changes of the test on $N$.
This concerns time spent in the set, not whether the path visits it.

## Sources

Derived from the stated mean identity for the indicator and nonnegativity.
