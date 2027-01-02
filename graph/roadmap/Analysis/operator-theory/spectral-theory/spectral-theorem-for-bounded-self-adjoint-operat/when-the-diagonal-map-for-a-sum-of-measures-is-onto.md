# When the diagonal map for a sum of measures is onto

Let $\rho_1,\rho_2$ be finite positive measures on a common measurable space $Y$ and set $\rho=\rho_1+\rho_2$. For complex-valued functions the map

$$\Delta:L^2(\rho)\longrightarrow L^2(\rho_1)\oplus L^2(\rho_2),\qquad [g]_\rho\longmapsto([g]_{\rho_1},[g]_{\rho_2})$$

is an isometry. The following are equivalent:

1. $\Delta$ is onto.
2. The pair $([1]_{\rho_1},[0]_{\rho_2})$ lies in its range.
3. $\rho_1$ and $\rho_2$ are mutually singular.

This includes zero measures.

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [A norm-preserving semilinear map](../../../banach-spaces/normed-spaces/linear-isometries-of-normed-spaces/a-norm-preserving-semilinear-map.md)
- [Separation by a measurable set](../../../../MeasureTheory/absolute-continuity-densities/mutually-singular-measures/separation-by-a-measurable-set.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Strongly measurable function](../../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/strongly-measurable.md)
- [The quotient of almost everywhere strongly measurable functions](../../../../MeasureTheory/lp-spaces/almost-everywhere-strongly-measurable-functions/the-quotient-of-almost-everywhere-strongly-measu.md)
- [Second-countable topological space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md): for the scalar target $\mathbb C$.
- For complex-valued functions, measurability and strong measurability agree (Mathlib, `stronglyMeasurable_iff_measurable`).
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Integrating summands separately](../../../../MeasureTheory/integration/bochner-integration-and-integrability/integration-against-a-sum-of-measures/integrating-summands-separately.md): for integrable squared norms.
- The nonnegative integral for a sum of two measures is the sum of the two integrals, including infinite values (Mathlib, `MeasureTheory.lintegral_add_measure`).
- [Pasting two measurable maps on a measurable set](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md)

## Expansion

For the implication from 2 to 3, take the measurable level set where a representative of the preimage equals one. For 3 to 1, use a separating set to paste representatives of an arbitrary pair.

## Sources

Derived here from the linked results.
