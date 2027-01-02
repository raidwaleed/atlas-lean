# Sampling a local martingale under a compensator cap

Let $N,A$ be real, adapted, nondecreasing right-continuous processes starting at zero on a filtered probability space with right-continuous filtration containing all null sets at time zero. Suppose $M=N-A$ is a local martingale. Let $T$ be an almost surely finite stopping time such that $A_T\le H$ almost surely for a finite constant $H\ge0$. Use value zero at infinite times.

Then the stopped values $(M_S)_{S\le T}$, indexed by stopping times, form a uniformly integrable family closed by $M_T$: for each such $S$,

$$\mathbb E[M_T\mid\mathcal F_S]=M_S\quad\text{almost surely}.$$

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Stopped values at stopping times with countably many values](../../martingales/stopping-times-and-martingale-problems/stopped-values-at-countably-valued-stopping-times.md): item 1 for the definition of $\mathcal F_R$ and the σ-algebra assertion only.
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Uniform integrability](../../martingales/uniform-integrability/uniform-integrability.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

- [Sampling an increasing process on the stopping-time σ-algebra](sampling-an-increasing-process-on-the-stopping-time-sigma-field.md): apply to each of $N$ and $A$, including at the intermediate stops below.
- [Constant times are stopping times](../../martingales/stopping-times-and-martingale-problems/constant-times-are-stopping-times.md)
- [The minimum of two stopping times is a stopping time](../../martingales/stopping-times-and-martingale-problems/minimum-of-two-stopping-times.md)
- [Optional stopping for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md): apply only to the true martingales $M^{L_n}$ at times bounded by $n$. Their paths remain right-continuous.
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md): use the bounded-time identity on events in $\mathcal F_{S\wedge n}$.
- [Integrability on a finite-measure set from an almost everywhere bound](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/integrability-on-a-finite-measure-set-from-a-bound.md): the clock at every intermediate stop is bounded almost surely by $H$.
- [The sum of two integrable functions is integrable](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-add.md): the localized count is the sum of the sampled martingale and clock.
- [Integrability of a constant left multiple](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-const-mul.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Integral of a constant](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Monotonicity of the integral almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md)
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): use nonnegative counts, not the signed martingale.
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md): the nonnegative limit has finite expectation.
- [Constant functions are integrable on a finite measure space](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [A global big-O bound preserves integrability](../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md): use the envelope below, setting variables to zero on an exceptional null set if necessary.
- [Pasting two measurable maps on a measurable set](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): use the same envelope for the tested stopped values and its own tails.
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md): the limiting integrals over all $B\in\mathcal F_S$ identify the conditional expectation.

## Expansion

Choose increasing localizers $L_n\to\infty$ almost surely and put $R_n=T\wedge n\wedge L_n$. Sampling $M^{L_n}$ at $T\wedge n$ and at zero gives

$$\mathbb E N_{R_n}=\mathbb E A_{R_n}\le H.$$

The counts increase to $N_T$ almost surely, since eventually $R_n=T$ on every path where $T$ is finite and the localizers diverge. Set the counts to zero on the common null exception for monotone convergence. Thus $\mathbb E N_T\le H$. In particular $W=N_T+H$ is integrable and dominates $|M_R|$ for every stop $R\le T$ almost surely. The tail expectations are bounded by $\mathbb E[W\mathbf1_{\{W>K\}}]\to0$ as $K\to\infty$.

For $B\in\mathcal F_S$ use $B_n=B\cap\{S\le n\}$. This event belongs to $\mathcal F_{S\wedge n}$: below $n$ its test at $t$ is $B\cap\{S\le t\}$, and from $n$ on it is $B_n\in\mathcal F_n$. Sample $M^{L_n}$ at $S\wedge n$ and $T\wedge n$ to get

$$\mathbb E[\mathbf1_{B_n} M_{S\wedge n\wedge L_n}]=\mathbb E[\mathbf1_{B_n} M_{R_n}].$$

Both samples stabilize almost surely and $B_n$ increases to $B$ up to a null set. Pass to the limit under $W$.

## Sources

- The result is derived here.
