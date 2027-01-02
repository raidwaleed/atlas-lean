# Smoothness of the divergence by even moments

Let $W$ be an isonormal process over a separable real Hilbert space $H$
on the completed space it generates. If $U\in\mathbb D^\infty(H)$ then
$U\in\operatorname{Dom}(\delta)$ and $\delta(U)\in\mathbb D^\infty$.
For each integer $k\ge0$ and even integer $p\ge2$ there is a constant
$C_{k,p}$ independent of $U$ and $H$ such that

$$
\|\delta(U)\|_{k,p}\le C_{k,p}\,\|U\|_{k+p,p;H}.
$$

This estimate allows a loss of $p$ derivatives.

## Depends on

- [Isonormal Gaussian process and Wiener chaoses](isonormal-gaussian-process-and-wiener-chaos.md)
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Completion of a measure](../../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](malliavin-derivative-and-sobolev-spaces.md)
- [Malliavin smooth tensor fields](malliavin-smooth-tensor-fields.md)
- [Skorokhod divergence operator and Malliavin integration by parts](skorokhod-divergence-and-malliavin-integration-by-parts.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Orthonormal bases of a completed Hilbert tensor product](../../../../Analysis/hilbert-spaces/hilbert-tensor-products/completed-tensor-product.md)

## Proof depends on

- [Orthonormal bases in finite dimension](../../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Characteristic function of a measure](../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Characteristic function of a Gaussian vector](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md)
- [Characteristic function of a sum of independent random variables](../../../characteristic-functions/independence-and-characteristic-functions/characteristic-function-independent-sum.md)
- [Coordinates of a product of probability spaces are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Characteristic functions determine finite measures](../../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)
- [Absolute moments of a centered Gaussian are integrable](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/integrable-abs-rpow-gaussian-real.md)
- [Stein's lemma](../../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integrable-and-integral-sub-mul-gaussian.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Partial derivative along a coordinate axis](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Derivative of a product of functions with values in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Pairing slots of Malliavin smooth tensors](pairing-slots-of-malliavin-smooth-tensors.md): contract all shared indices of two distinct factors at once.
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Hölder’s inequality for nonnegative functions](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [Comparison of the $L^p$ seminorms on a probability space](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md)
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [$L^p$ convergence through representatives](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/lp-convergence-through-representatives.md)

## Expansion

First work in orthonormal coordinates for a finite cylinder. In an even
moment move one divergence at a time onto the other factors. Commuting
a coordinate derivative past a divergence leaves a divergence of a
derivative plus a component of the original field.

## Sources

Derived by repeated finite-dimensional Gaussian integration by parts.
