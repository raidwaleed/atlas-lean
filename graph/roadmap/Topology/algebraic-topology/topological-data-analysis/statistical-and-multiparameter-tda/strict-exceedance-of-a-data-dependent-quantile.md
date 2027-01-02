# Strict exceedance of a data-dependent quantile

Let $T$ be a real random variable on a probability space $(\Omega,\mathcal F,P)$,
with distribution function $F(t)=P(T\le t)$. For each $\omega\in\Omega$ let $G_\omega$
be the distribution function of a probability measure on $\mathbb R$. Fix $0<\alpha<1$
and suppose the following threshold is measurable:

$$
Z(\omega)=\inf\{t\in\mathbb R:G_\omega(t)\ge1-\alpha\}.
$$

Let $0\le\varepsilon<1-\alpha$ and $0\le\delta\le1$. Suppose there is a measurable event
$E$ with $P(E)\ge1-\delta$ such that

$$
G_\omega(t)\le F(t)+\varepsilon\qquad(\omega\in E,\ t\in\mathbb R).
$$

Then

$$
P(T>Z)\le\alpha+\varepsilon+\delta.
$$

The threshold need not be independent of $T$. Both distribution functions may have jumps,
and the bound also applies to point masses.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md), for the law of $T$.
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Distribution function](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md), for $F$ and $G_\omega$.
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md), for $Z$.

## Proof depends on

- [The cdf at the quantile is at least the level](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-mem.md), for $G_\omega$ at level $1-\alpha$ and $F$ at level $1-\alpha-\varepsilon$.
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md), for the deterministic lower bound on $Z$ on $E$.
- [A cutoff at the upper quantile level gives a level-α test](../../../../Probability/hypothesis-testing/multiple-testing/valid-p-values-and-false-discovery-proportion/confidence-sets-and-test-inversion/measure-real-lt-le-of-le-cdf.md), for $P(T>q)\le\alpha+\varepsilon$ with $q$ the fixed quantile of $T$ at level $1-\alpha-\varepsilon$.
- [Removing a subset of finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/finite-measure-difference.md), for probabilities of complements.
- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md) and [countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md), for the union of the exceptional event and a fixed upper tail of $T$.

## Expansion

For a conditional bootstrap distribution, verify measurability of the quantile and obtain a single event on which the distribution function comparison holds at all thresholds.

## Sources

The bound is derived here.
