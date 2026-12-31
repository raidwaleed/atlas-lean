# Recovering the jump count from a unit bracket

On a filtered probability space let $Q$ be a real càdlàg martingale
starting at zero, square integrable at each finite time, with all jumps
of size $+1$. Assume $Q_t^2-t$ is a martingale and, on each finite
horizon $T$, $\mathbb E[Q_T L_T]=0$ for every bounded martingale $L$
starting at zero with almost surely continuous paths.

Almost surely, simultaneously for every $t\ge0$,

$$
Q_t+t=\#\{s\in(0,t]:Q_s-Q_{s-}=1\}.
$$

In particular the right side is finite on each bounded interval.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Càdlàg functions tend to their strict left limits](../../convergence-of-measures/skorokhod-space/cadlag-strict-left-limit.md)
- [The strict left limit](../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Square integrability and the squared norm](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/square-integrability-and-the-squared-norm.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Almost sure equality of entire paths](../../stochastic-processes/indistinguishable-processes/almost-sure-equality-of-entire-paths.md)

## Proof depends on

- [Continuous martingale tests before and after augmentation](../../martingales/stopping-times-and-martingale-problems/continuous-martingale-tests-before-and-after-augmentation.md)
- [The usual augmentation is complete and right-continuous](../../martingales/stopping-times-and-martingale-problems/the-usual-augmentation-is-complete-and-right-continuous.md)
- [Martingales and martingale problems are preserved by the usual augmentation](../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md): item 1, applied to both martingales on finite horizons.
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/semimartingale.md)
- [Stochastic integral against a semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/stochastic-integral-against-a-semimartingale.md)
- [Derivative of an integer power over a normed field](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-an-integer-power.md)
- [Continuity of the real ring operations](../../../Topology/topological-rings-fields/the-real-numbers-form-a-topological-ring/continuity-of-the-real-ring-operations.md)
- [Quadratic covariation of semimartingales](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/quadratic-covariation-of-semimartingales.md)
- [Change-of-variables formula for semimartingales with jumps](../../stochastic-calculus/it-s-formula/change-of-variables-formula-for-semimartingales-with-jumps.md): apply to the square.
- [Constant times are stopping times](../../martingales/stopping-times-and-martingale-problems/constant-times-are-stopping-times.md)
- [The minimum of two stopping times is a stopping time](../../martingales/stopping-times-and-martingale-problems/minimum-of-two-stopping-times.md)
- [The maximum of two stopping times is a stopping time](../../martingales/stopping-times-and-martingale-problems/maximum-of-two-stopping-times.md)
- [Optional stopping for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [The conditional expectation is measurable for the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/strongly-measurable-cond-exp.md)
- [Taking out what is known](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Function of bounded variation on a set](../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Positive integer multiples in the real line](../../../SetTheory/number-systems/archimedean-property-of-the-real-line/archimedean-positive-multiples.md)
- [Quadratic sums of a continuous function of bounded variation vanish](../../stochastic-calculus/construction-of-brownian-motion/quadratic-variation-of-brownian-motion/tendsto-sum-sq-increments-of-bounded-var.md)
- [Convergence in probability via subsequential a.s. convergence](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)
- [Rational density in an Archimedean ordered field](../../../SetTheory/number-systems/archimedean-property-of-the-real-line/rational-density.md)

## Expansion

Show that $[Q]_t-t$ is a true martingale by stopping first and using
monotonicity of $[Q]$. Its difference from $Q$ is continuous. Test
against bounded stops of that difference before identifying the count.

## Sources

The argument is derived here.
