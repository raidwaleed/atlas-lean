# Pareto distributions

For real parameters $t,r$, the real Pareto density function in Mathlib takes value $r t^r x^{-(r+1)}$ when $x≥t$, and zero when $x<t$, using real powers.

## Idea

The cutoff removes values below the scale; above it, increasing $x$ by a constant factor changes the density by a fixed power of that factor.

## Statements

- [A power-law profile above a threshold](a-power-law-profile-above-a-threshold.md) (`ProbabilityTheory.paretoPDFReal`)

## In Mathlib

- [`ProbabilityTheory.paretoMeasure`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Distributions/Pareto.lean#L121 "ProbabilityTheory.paretoMeasure"): forming the measure from its density.
- [`ProbabilityTheory.isProbabilityMeasure_paretoMeasure`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Distributions/Pareto.lean#L124 "ProbabilityTheory.isProbabilityMeasure_paretoMeasure"): positive scale and shape suffice for the resulting measure to be a probability measure.
