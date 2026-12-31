# Poisson characterization by a unit bracket

Let $Q=(Q_t)_{t\ge0}$ be a real martingale on a filtered probability space, with $Q_0=0$ and $\mathbb E[Q_t^2]<\infty$ at each finite time $t$. Assume that $Q$ is purely discontinuous (its continuous martingale part vanishes), that every jump is $+1$, and that its predictable quadratic variation, the compensator of $Q^2$, satisfies

$$
\langle Q,Q\rangle_t=t,\qquad t\ge0.
$$

The formalization target is that $Q$ is a compensated Poisson process of rate one, meaning that $(Q_t+t)_{t\ge0}$ is a Poisson process of rate one.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Poisson process](../poisson-processes/is-poisson-process.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Càdlàg functions tend to their strict left limits](../../convergence-of-measures/skorokhod-space/cadlag-strict-left-limit.md)
- [The strict left limit](../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Square integrability and the squared norm](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/square-integrability-and-the-squared-norm.md)
- [Generators of the predictable sigma-algebra](../../stochastic-processes/the-predictable-sigma-algebra/generators-of-the-predictable-sigma-algebra.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Integrating the pointwise inner product](../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)

## Proof depends on

- [Change-of-variables formula for semimartingales with jumps](../../stochastic-calculus/it-s-formula/change-of-variables-formula-for-semimartingales-with-jumps.md)
- [Optional stopping for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Characteristic function of the exponential distribution](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-clock-race-and-characteristic-function/char-fun-exp-measure.md)
- [Characteristic functions determine finite measures](../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)
- [Interarrival times of a counting process](../poisson-processes/interarrival.md)
- [Independent Poisson increments from exponential interarrivals](../poisson-processes/has-law-count-increments.md)
- [Exponential interarrivals give a Poisson process](../poisson-processes/is-poisson-process-count.md)
- [Recovering the jump count from a unit bracket](recovering-the-jump-count-from-a-unit-bracket.md)
- [The usual augmentation is complete and right-continuous](../../martingales/stopping-times-and-martingale-problems/the-usual-augmentation-is-complete-and-right-continuous.md)
- [Closed subspaces as ranges of orthogonal projections](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [Martingales and martingale problems are preserved by the usual augmentation](../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md): item 1 for the usual augmentation.
- [Stopping a compensated count across one arrival gap](../poisson-processes/stopping-a-compensated-count-across-one-arrival-gap.md)
- [The unit exponential law from truncated means](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-clock-race-and-characteristic-function/the-unit-exponential-law-from-truncated-means.md)
- [The measure restricted to a subset](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Transporting a measure along a function](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Integrals against the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-exp-measure-eq-set-integral.md)
- [Continuity of the real ring operations](../../../Topology/topological-rings-fields/the-real-numbers-form-a-topological-ring/continuity-of-the-real-ring-operations.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Testing measurability on open upper rays](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/upper-rays.md)
- [Pointwise difference of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/difference.md)
- [Hitting time of a counting process](../poisson-processes/hitting-time.md): use the real-valued convention only after proving finiteness.
- [Arrival times from interarrival times](../poisson-processes/arrival-time.md)
- [Hitting times as arrival times](../poisson-processes/arrival-time-interarrival.md)
- [Counting process of interarrival times](../poisson-processes/count.md)
- [Count between arrival times](../poisson-processes/count-of-gap.md)
- [Almost sure equality of entire paths](../../stochastic-processes/indistinguishable-processes/almost-sure-equality-of-entire-paths.md)

## Expansion

Use the càdlàg martingale convention. Here the unit predictable bracket
means that $Q_t^2-t$ is a martingale. For pure discontinuity use the
orthogonality of the terminal value to continuous square-integrable
martingales starting at zero on the same finite horizon. Only bounded
test martingales are needed here. For a continuous test in the full
augmented filtration, its value at $T>0$ agrees almost surely with
the limit from earlier rational times, so it has a version measurable
at the endpoint of the augmentation on $[0,T]$.

Formalize first the identification of $Q_t+t$ with the jump count.
Stop across each arrival gap, keeping an arbitrary event observable
at its start. Apply the truncated-mean criterion under the probability
conditioned on that event when it has positive probability. This gives
both finiteness and independence from the past, starting at time zero.

## Sources

- P.-A. Meyer, *Démonstration simplifiée d’un théorème de Knight*, Séminaire de probabilités (Strasbourg) 5 (1971), 191–195, [Theorem 1′ and the first-jump argument, p. 194](https://www.numdam.org/item/SPS_1971__5__191_0.pdf#page=5).
- G. Pang, R. Talreja and W. Whitt, *Martingale proofs of many-server heavy-traffic limits for Markovian queues*, Probability Surveys 4 (2007), 193–267, [§3.2, pp. 208–209](https://www.columbia.edu/~ww2040/PangTalrejaWhitt2007pub.pdf#page=16), for square integrability and the predictable bracket.
