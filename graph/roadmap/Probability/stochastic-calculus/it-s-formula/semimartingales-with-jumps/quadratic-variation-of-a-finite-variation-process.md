# Quadratic variation of a finite variation process

Let $X$ be a real adapted càdlàg process starting at zero on a filtered
probability space with a right-continuous filtration. Suppose every path
has finite variation on each bounded time interval. Then $X$ is a
semimartingale and its optional quadratic variation satisfies, almost
surely for all $t\ge0$,

$$
[X]_t=\sum_{0<s\le t}(X_s-X_{s-})^2.
$$

The sum is finite in value even if there are infinitely many jumps on
the interval.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Càdlàg functions tend to their strict left limits](../../../convergence-of-measures/skorokhod-space/cadlag-strict-left-limit.md)
- [The strict left limit](../../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)
- [Function of bounded variation on a set](../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)
- [Semimartingale](semimartingale.md)
- [Quadratic covariation of semimartingales](quadratic-covariation-of-semimartingales.md)
- [Almost sure equality of entire paths](../../../stochastic-processes/indistinguishable-processes/almost-sure-equality-of-entire-paths.md)

## Proof depends on

- [Stochastic integral against a semimartingale](stochastic-integral-against-a-semimartingale.md): use the decomposition with zero local martingale part.
- [Change of variables for functions of finite variation](change-of-variables-for-finite-variation-functions.md): take $F(x)=x^2$.
- [Derivative of an integer power over a normed field](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-an-integer-power.md): use exponent two, including at zero.
- [Continuity of the real ring operations](../../../../Topology/topological-rings-fields/the-real-numbers-form-a-topological-ring/continuity-of-the-real-ring-operations.md)
- [The Borel measure induced by a monotone right-continuous function](../../../../MeasureTheory/measures/regular-measures/the-measure-associated-to-a-stieltjes-function/the-borel-measure-induced-by-a-monotone-right-co.md)
- [Jordan decomposition of a finite signed measure](../../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md)
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): apply to both positive measures in the signed integral.

## Expansion

Identify the integral of $X_-$ in the bracket definition with the
pathwise Stieltjes integral. Subtract twice that integral from the
change in the square.

## Sources

Derived from the finite variation change of variables formula and the definition of covariation.
