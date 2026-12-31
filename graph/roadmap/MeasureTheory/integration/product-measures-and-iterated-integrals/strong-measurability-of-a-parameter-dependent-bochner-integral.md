# Strong measurability of a parameter-dependent Bochner integral

Let $X$ and $Y$ be measurable spaces, let $\nu$ be an s-finite measure on $Y$, that is, a countable sum of finite measures, and let $G$ be a real normed vector space. Let $f : X \times Y \to G$ be [strongly measurable](../../measurable-spaces/strongly-measurable-functions/strongly-measurable.md) for the [product σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md). For $G = \mathbb R$ this means that $f$ is measurable for the product σ-algebra and the Borel σ-algebra of $\mathbb R$. Then

$$
x \longmapsto \int_Y f(x, y) \, d\nu(y)
$$

is a strongly measurable function from $X$ to $G$.

The integral is the Bochner integral, which for real functions is the Lebesgue integral. No integrability is assumed: the integral is $0$ at every $x$ for which the section $f(x, \cdot)$ is not integrable, and at every $x$ when $G$ is not complete. For functions with values in $[0, \infty]$, see [Measurability of a nonnegative parameter integral](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/measurability-of-a-nonnegative-parameter-integral.md).

## Sources

- Mathlib, [`MeasureTheory.StronglyMeasurable.integral_prod_right'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L72-L76).
- Mathlib, [`stronglyMeasurable_iff_measurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean#L699-L702), for the case $G = \mathbb R$.
