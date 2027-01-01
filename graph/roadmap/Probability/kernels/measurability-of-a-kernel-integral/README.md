# Measurability of a kernel integral

For a kernel $P:X\to Y$ and a measurable function $f:Y\to[0,\infty]$, the extended nonnegative integral $x\mapsto\int f(y)\,P(x,dy)$ is measurable.

## Idea

For an indicator this map just evaluates the kernel on one event. Nonnegative simple functions give finite weighted sums of these evaluations, and measurable functions are reached by increasing limits.

## Statements

- [Integrating a nonnegative measurable function](integrating-a-nonnegative-measurable-function.md) (`Measurable.lintegral_kernel`)

## In Mathlib

- [`MeasureTheory.StronglyMeasurable.integral_kernel`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Kernel/MeasurableIntegral.lean#L56 "MeasureTheory.StronglyMeasurable.integral_kernel"): strong measurability for a vector-valued kernel integral.
- [`ProbabilityTheory.Kernel.integral_deterministic`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Kernel/Integral.lean#L63 "ProbabilityTheory.Kernel.integral_deterministic"): evaluation at the chosen output when integrating a deterministic kernel.
- [`ProbabilityTheory.Kernel.integral_integral_indicator`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Kernel/SetIntegral.lean#L29 "ProbabilityTheory.Kernel.integral_integral_indicator"): restricting the outer integral of an iterated kernel integral.
- [`ProbabilityTheory.integral_compProd`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Kernel/Composition/IntegralCompProd.lean#L230 "ProbabilityTheory.integral_compProd"): iterated integration for a kernel composition-product.
