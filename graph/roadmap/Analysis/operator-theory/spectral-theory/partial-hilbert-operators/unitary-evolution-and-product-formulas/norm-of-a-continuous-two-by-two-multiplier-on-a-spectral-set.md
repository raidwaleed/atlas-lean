# Norm of a continuous two-by-two multiplier on a spectral set

Let $(\Omega,\mu)$ be a finite measure space. Let $S\subseteq\mathbb R$ be closed and nonempty and $m:\Omega\to S$ measurable, with $\mu\{x:|m(x)-a|<\varepsilon\}>0$ for every $a\in S$ and $\varepsilon>0$. Suppose $F:S\to\mathbb C^{2\times2}$ is continuous and bounded in the Euclidean operator norm.

Multiplication by $F(m(x))$ defines a bounded operator $T$ on $L^2(\Omega,\mu;\mathbb C^2)$ and

$$\|T\|=\sup_{a\in S}\|F(a)\|.$$

In particular the norm sees the value at each point of $S$ even if its individual preimage has measure zero.

## Depends on

- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Least upper bound of a subset](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Composition of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [An essentially bounded multiple of an $L^2$ function is in $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/mem-lp-mul-of-mem-lp-top.md): use each of the four scalar entries.
- [Integrating the pointwise inner product](../../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)
- [Monotonicity of the integral almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md)
- [Integral of a constant on a set](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Normalized indicator of a set of finite positive measure](../../../integral-and-multiplication/multiplication-operators-on-l/exists-unit-vector.md)

## Expansion

For the upper bound integrate the squared pointwise estimate. For the reverse bound fix a unit vector $z\in\mathbb C^2$ and use a normalized indicator times $z$ on the preimage of a small neighborhood of $a$. No continuous choice of maximizing vectors is needed.

## Sources

Derived here from the linked results.
