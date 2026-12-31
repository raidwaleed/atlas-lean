# Stopping a compensated count across one arrival gap

Let $N$ be an adapted nondecreasing integer-valued càdlàg process
starting at zero, with jumps of size one, on a filtered probability
space. Suppose $N_t-t$ is a martingale. Put

$$
S_k=\inf\{t\ge0:N_t\ge k\},\qquad \inf\varnothing=\infty.
$$

For an integer $k\ge0$ with $S_k<\infty$ almost surely, let
$W=S_{k+1}-S_k$ on that event and set $W=0$ otherwise. Allow $W=\infty$ until
finiteness has been established. For every $B\in\mathcal F_{S_k}$
and every real $h\ge0$,

$$
\Pr(B\cap\{W\le h\})=\mathbb E[\mathbf 1_B(W\wedge h)].
$$

Here $\mathcal F_S$ consists of ambient measurable events $B$ such that
$B\cap\{S\le t\}\in\mathcal F_t$ at every finite $t$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Càdlàg functions tend to their strict left limits](../../convergence-of-measures/skorokhod-space/cadlag-strict-left-limit.md)
- [The strict left limit](../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)

## Proof depends on

- [Existence of infima in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-infimum-existence.md)
- [Constant times are stopping times](../../martingales/stopping-times-and-martingale-problems/constant-times-are-stopping-times.md)
- [The minimum of two stopping times is a stopping time](../../martingales/stopping-times-and-martingale-problems/minimum-of-two-stopping-times.md)
- [Stopped values at stopping times with countably many values](../../martingales/stopping-times-and-martingale-problems/stopped-values-at-countably-valued-stopping-times.md): item 1 for the sigma-algebra at a stopping time.
- [Optional stopping for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Continuity of the real ring operations](../../../Topology/topological-rings-fields/the-real-numbers-form-a-topological-ring/continuity-of-the-real-ring-operations.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Testing measurability on open upper rays](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/upper-rays.md)
- [Pointwise difference of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/difference.md)

## Expansion

On $B\cap\{S_k\le m\}$ compare the count at $S_k$ and at the earlier
of $S_k+h$ and $S_{k+1}$. Cap both stopping times before using optional
stopping. This includes the first jump when $k=0$.

## Sources

The argument is derived here.
