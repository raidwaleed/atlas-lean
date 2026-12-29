# The minimal risk is the integral of the minimal inner risks

The least risk over all measurable predictors is found by minimising the conditional risk at each input separately.

Let $\mathcal X$ be a measurable space, let $\mathcal Y$ be a Polish space with its [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md), let $\mu$ be a probability measure on $\mathcal X$ and let $\kappa$ be a [Markov kernel](../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md) from $\mathcal X$ to $\mathcal Y$. Let $P=\mu\otimes\kappa$ be their [joint measure](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measure-kernel-product.md) on $\mathcal X\times\mathcal Y$. For a loss $L$ on $\mathcal Y\times\mathbb R$ and a measurable $f\colon\mathcal X\to\mathbb R$ let

$$
\mathcal R_{L,P}(f)=\int_{\mathcal X\times\mathcal Y}L(y,f(x))\,P(dx,dy)\in[0,\infty],\qquad \mathcal R^*_{L,P}=\inf_f\mathcal R_{L,P}(f),
$$

with the infimum over all measurable $f$. With the [inner risks](inner-risks-and-calibration-functions.md) of the measures $\kappa(x)$, the following holds.

1. For every measurable $f$, $\mathcal R_{L,P}(f)=\int_{\mathcal X}\mathcal C_{L,\kappa(x)}(f(x))\,\mu(dx)$.
2. The function $x\mapsto\mathcal C^*_{L,\kappa(x)}$ is measurable for the completion of $\mu$.
3. For every $\varepsilon>0$ there is a measurable $f$ with $\mathcal C_{L,\kappa(x)}(f(x))\le\mathcal C^*_{L,\kappa(x)}+\varepsilon$ for $\mu$-almost every $x$.
4. With the integral for the completion of $\mu$,

    $$
    \mathcal R^*_{L,P}=\int_{\mathcal X}\mathcal C^*_{L,\kappa(x)}\,\mu(dx).
    $$

Both sides of the last formula may be infinite.

## Depends on

- [Inner risks, calibration functions and calibrated losses](inner-risks-and-calibration-functions.md)
- [Joint measure of a measure and a kernel](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measure-kernel-product.md)
- [A probability law at every input](../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Tonelli's theorem for a measure and a kernel](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/lintegral-comp-prod.md)
- [Measurability of a parameter-dependent kernel integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md)
- [Probability measures on a Polish space form a Polish space](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [The Borel σ-algebra of the space of probability measures](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/borel-sigma-algebra-of-the-space-of-probability-measures.md)
- [Lower semianalytic functions](../../../../MeasureTheory/measures/semianalytic-functions/lower-semianalytic-functions.md)
- [Measurable images of measurable sets are analytic](../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-images-of-borel-sets-are-analytic.md)
- [Projection theorem for semianalytic functions](../../../../MeasureTheory/measures/analytic-and-universal-measurability/projection-theorem-for-semianalytic-functions.md)
- [ε-optimal measurable selectors for lower semianalytic functions](../../../../MeasureTheory/measures/analytic-and-universal-measurability/epsilon-optimal-analytically-measurable-selectors.md)
- [Universal σ-algebra and universally measurable maps](../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md), for the Borel sets that agree with a universally measurable set up to a null set
- [Analytic sets are universally measurable](../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-sets-are-universally-measurable.md)
- [Borel modifications of universally measurable functions](../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-modifications-of-universally-measurable-functions.md)
- [Completion of a measure](../../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md)
- [Additivity of the integral when one function is measurable](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)

## Expansion

A good expansion proves first that the inner risk is a Borel function on the product of the space of probability measures on $\mathcal Y$ and the line, then item 3, and then item 4.

## Related topics

- [Bayes risk over a finite action space](../../../../Probability/bayesian-statistics/decision-theory/measurable-bayes-actions-over-a-finite-action-sp/bayes-risk-eq-lintegral-i-inf-of-finite.md)

## Sources

- I. Steinwart, *How to compare different loss functions and their risks*, Constructive Approximation 26(2) (2007), Sections 2–3, <https://doi.org/10.1007/s00365-006-0662-3>, for the risks and the inner risks.
- The statement in this form and its proof are derived here.
