# Band occupation moments at inaccessible endpoints

Let $X$ be a regular diffusion on a real interval $(a,b)$ with no interior
killing, continuous drift and continuous positive infinitesimal variance
there. Start it at $p\in(a,b)$ and let $T^*$ be its first exit time, with
$\inf\varnothing=\infty$. Suppose at least one endpoint is inaccessible.
No finite scale limit is required at that endpoint.

Fix $a<c\le d<b$. Take $a_n\downarrow a$ and $b_n\uparrow b$ with
$a<a_n<\min\{c,p\}$ and $\max\{d,p\}<b_n<b$ for every $n$.
Let $T_n$ be the first exit from $(a_n,b_n)$ and put

$$A(t)=\int_0^t\mathbf 1_{[c,d]}(X_s)\,ds,\qquad 0\le t\le T^*.$$

For every integer $k\ge1$,

$$\mathbb E_p[A(T_n)^k]\uparrow\mathbb E_p[A(T^*)^k]\quad\text{in }[0,\infty].$$

In particular, the first and second moments are the limits of the
[band mean](mean-band-occupation.md) and the formula in
[Second moment of time spent in an interior band](second-moment-of-time-spent-in-an-interior-band.md)
computed with $G_{a_n,b_n}$, even when $G_{a,b}$ would involve infinite
scale values.

## Depends on

- [Green density on a stopping interval](interval-green-density.md)
- [Hitting times of closed sets by continuous adapted processes](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Regular diffusions on an interval and their scale functions](regular-diffusions/regular-diffusion-on-an-interval.md)
- [Scale function and exit probabilities for one-dimensional diffusions (process level)](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md)
- [Speed density of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/scale-and-speed-of-one-dimensional-diffusions/speed-density.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The measure restricted to a subset](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Adjoining both infinities to the real line](../../../SetTheory/number-systems/the-extended-real-line/adjoining-both-infinities-to-the-real-line.md)
- [Monotone functions on preorders](../../../Order/ordered-sets/monotone-functions-maxima-and-minima/monotone-functions-on-preorders/monotone-functions-on-preorders.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Mean occupation time of a frequency band](mean-band-occupation.md)
- [Second moment of time spent in an interior band](second-moment-of-time-spent-in-an-interior-band.md)
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Exit times along an interior exhaustion](exit-times-along-an-interior-exhaustion.md): apply up to $T^*$ without evaluating the path at its lifetime.
- [Interval integrability from continuity on the closed segment](../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/interval-integrability-from-continuity-on-the-segment.md): apply to the two accessibility integrands on the closed interior segments.
- [Accessible endpoints give almost sure exit with finite mean exit time](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/finite-accessibility-integrals-at-both-endpoints.md): part 3 and its conclusion apply on each interior interval, not necessarily on the full interval.
- [Continuity of division-ring operations](../../../Topology/topological-rings-fields/topological-division-rings/continuity-of-division-ring-operations.md): the denominator of the speed density is positive on each closed interior interval.
- [Continuity of the ring operations in the order topology](../../../Topology/topological-rings-fields/the-order-topology-makes-a-linearly-ordered-fiel/continuity-of-the-ring-operations-in-the-order-t.md)
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Almost-everywhere equality in the lower integral](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/almost-everywhere-equality-in-the-lower-integral.md): a single finite stopping instant does not affect the time integral.
- [Lebesgue measure of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md)
- [Measurability of a constant indicator](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/constant-indicator.md): use the closed band and the time intervals $[0,T_n)$.
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Composition of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Measurability of multiplication on the extended nonnegative reals](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/multiplication-of-extended-nonnegative-numbers.md)
- [Pointwise product of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md): use repeated multiplication for the positive integer powers.
- [Positive integer powers preserve extended nonnegative suprema](../../../SetTheory/number-systems/arithmetic-of-extended-real-numbers/positive-integer-powers-preserve-extended-nonnegative-suprema.md): apply first to a pair of values for monotonicity and then to the whole sequence.
- [Suprema of sequences of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md)
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): first integrate in time along each path, then integrate the powers over paths.

## Expansion

Use half-open time intervals so that the indicator is never evaluated after
exit. Check the scale and speed conditions separately on each interior
interval. No common bound on the moments is required, and the limiting
formula does not substitute infinite scale values into a Green kernel.

## Sources

The stopping interval convention is from the following reference. The moment
limit is derived here.

Source: [S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes* (Chapter 15)][karlinTaylor1981second] (not read; unverified).

[karlinTaylor1981second]: https://search.worldcat.org/search?q=Karlin+Taylor+A+Second+Course+in+Stochastic+Processes+1981
