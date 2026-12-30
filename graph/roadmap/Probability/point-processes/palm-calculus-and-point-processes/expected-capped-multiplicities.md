# Expected point counts with capped multiplicities

Let $E$ be a measurable space. Let $\mathcal A$ be an algebra of
measurable subsets of $E$ containing a countable family that separates points: for any two
distinct points some member of the family contains exactly one of them. An algebra contains
$\varnothing$ and is closed under complements in $E$ and finite unions.

On a probability space with probability $\Pr$ and expectation $\mathbb E$, let $M$ be a random
finite counting measure on $E$. Thus each outcome gives a finite sum of unit point masses,
possibly empty and allowing repetitions, and $M(A)$ is measurable for every measurable $A$.
For an integer $r \ge 1$ put

$$
D_r(M) = \sum_{x\in E\,:\,M(\{x\})>0} \min\{r,M(\{x\})\}.
$$

Then $D_r(M)$ is measurable and its expectation in $[0,\infty]$ satisfies

$$
\mathbb E D_r(M) = \sup_{\pi}\sum_{A\in\pi}\sum_{j=1}^r \Pr(M(A)\ge j),
$$

where $\pi$ ranges over all finite partitions of $E$ into nonempty members of $\mathcal A$,
with the empty partition allowed for $E=\varnothing$.

## Depends on

- [Counting measure of a finite tuple of points](../poisson-point-processes/counting-measure.md)
- [Measurability of a random measure by evaluation](measurability-by-evaluation.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Counting measure of a set as a sum of indicators](../poisson-point-processes/counting-measure-apply.md)
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Additivity of the integral when one function is measurable](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)
- [Monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Expansion

Finite partitions in an algebra that separate every finite set of locations under refinement.

## Sources

- For the definitions only: `MathlibExt.Probability.PoissonPointProcess.countingMeasure` in `MathlibExt.Probability.Process.PoissonPointProcess`, and Mathlib's `MeasureTheory.IsSetAlgebra` in `Mathlib.MeasureTheory.SetAlgebra` and `MeasureTheory.Measure.instMeasurableSpace` in `Mathlib.MeasureTheory.Measure.GiryMonad`. The identity is derived here.
