# The unit exponential law from truncated means

Let $W$ be a measurable random variable with values in $[0,\infty]$
on a probability space. Suppose that for every finite $h\ge0$,

$$
\Pr(W\le h)=\mathbb E[W\wedge h].
$$

Then $W$ is finite almost surely and, after setting it to zero where
infinite, has the exponential law of rate one.

## Depends on

- [Probability measure](../../../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../foundations/probability-measures/probability-measure-map.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Expected value of a random variable](../../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Integrals against the exponential law](../exponential-distribution/integral-exp-measure-eq-set-integral.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Characteristic function of a measure](../../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Characteristic function of the exponential distribution](char-fun-exp-measure.md)
- [Characteristic functions determine finite measures](../../../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)
- [Transporting a measure along a function](../../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Finite geometric sum multiplied by one minus the ratio](../../../../../Algebra/big-operators/finite-geometric-sums/finite-geometric-sum-times-one-minus-the-ratio.md)
- [Complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Value of the complex exponential at zero](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [Natural powers of the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/natural-powers-of-the-complex-exponential.md)
- [Modulus of the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

First bound the mean by one. Take successive differences of the
truncation identity on a regular grid and weight them by the complex
exponential at the left endpoints. The last occupied cell may be partial.

## Sources

The argument is derived here.
