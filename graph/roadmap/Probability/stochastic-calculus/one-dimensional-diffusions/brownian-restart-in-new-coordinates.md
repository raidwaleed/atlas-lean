# Brownian restart in new coordinates

Let $I$ be a nonempty open real interval and $h:\mathbb R\to I$ a
homeomorphism with inverse $S$. Let $B$ be standard real Brownian motion
from zero on a probability space $(\Omega,\mathcal A,P)$, with measurable
coordinates and continuous paths on every outcome.
For each $p\in I$ put $X^p_t=h(S(p)+B_t)$ for $t\ge0$.

Fix $p\in I$ and let $\tau$ be a stopping time of the natural filtration
$(\mathcal F_t)$ of $X^p$ with $P(\tau<\infty)>0$. Under
$Q=P(\,\cdot\mid\tau<\infty)$ the conditional law of the future given
$\mathcal F_\tau$ is the law of the same process started at $X^p_\tau$:
for every measurable set $D$ of paths in $I^{[0,\infty)}$ with the product
σ-algebra,

$$
Q\bigl((X^p_{\tau+t})_{t\ge0}\in D\mid\mathcal F_\tau\bigr)
=K_D(X^p_\tau)\quad Q\text{-almost surely},\qquad
K_D(x)=P\bigl((X^x_t)_{t\ge0}\in D\bigr).
$$

Here $x\in I$. On $\{\tau=\infty\}$ use the constant future path at $p$
and set $X^p_\tau=p$.

## Depends on

- [Real Brownian motion: Brownian finite-dimensional laws and almost surely continuous paths](../construction-of-brownian-motion/real-brownian-motion/real-brownian-motion-brownian-finite-dimensional.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [Natural filtration of a family of functions](../../stochastic-processes/filtrations/filtration-natural.md)
- [Observable stopping decisions](../../stochastic-processes/stopping-times/observable-stopping-decisions.md)
- [The σ-algebra at a stopping time](../../../Biology/biochemistry/spatial-biochemistry/membrane-and-channel-transport/sigma-algebra-at-a-stopping-time.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Product σ-algebra of a family of measurable spaces](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Normalizing a measure on an event](../../foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md): use the indicator of the path event.
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Continuity of the ring operations in the order topology](../../../Topology/topological-rings-fields/the-order-topology-makes-a-linearly-ordered-fiel/continuity-of-the-ring-operations-in-the-order-t.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Composition of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Processes with measurable coordinates are adapted to their natural filtration](../construction-of-brownian-motion/quadratic-variation-of-brownian-motion/adapted-natural-of-measurable.md): use the common natural filtration of the two processes.
- [Observing a continuous process at a stopping time](../../martingales/stopping-times-and-martingale-problems/observing-a-continuous-process-at-a-stopping-time.md): apply to $B$ and recover $X^p_\tau$ from $B_\tau$.
- [A stopping time shifted by a constant is a stopping time](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/strong-markov-property-of-the-wright-fisher-diff/is-stopping-time-add-const.md): use the stopped-value result also at $\tau+t$.
- [Pointwise difference of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/difference.md)
- [Borel σ-algebra of a countable product of second-countable spaces](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md)
- [Strong Markov property of Brownian motion](../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md): the future increments are independent of $\mathcal F_\tau$ under $Q$.
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Translation of paths is measurable](../markov-properties-and-paths-of-brownian-motion/markov-property-of-processes-with-independent-in/measurable-bm-phi.md): translate the increment path by $S(x)$ before applying $h$ coordinatewise.
- [Product σ-algebra generated by measurable rectangles](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/product-sigma-algebra.md)
- [Measurability of a map into a dependent product from coordinate measurability](../construction-of-brownian-motion/standard-brownian-law/measurable-sle-driving-path.md)
- [Rectangles of a Borel set and a path cylinder form a π-system](../markov-properties-and-paths-of-brownian-motion/markov-property-of-processes-with-independent-in/is-pi-system-bm-cyl-rectangles.md)
- [Cylinder rectangles generate the product σ-algebra](../markov-properties-and-paths-of-brownian-motion/markov-property-of-processes-with-independent-in/prod-eq-generate-from-bm-cyl-rectangles.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [The measure restricted to a subset](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Outer measure of a Cartesian rectangle](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md)
- [Measurability of vertical section measures](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/vertical-section-measures.md)
- [Product measure by vertical sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Change of variables formula for expected values](../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)

## Expansion

First compare the two natural filtrations at each deterministic time.
Then test the conditional law on past events, using the stopped Brownian
value and the centered future path as the two coordinates.

## Sources

Derived from the strong Markov property of real Brownian motion.
