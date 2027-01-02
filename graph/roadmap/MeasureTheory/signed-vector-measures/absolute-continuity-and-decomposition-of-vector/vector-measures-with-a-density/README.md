# Vector measures with a density

Let $μ$ be a measure, $f$ an integrable function with values in a real normed vector space, and $S$ a measurable set. The vector measure with density $f$ relative to $μ$ assigns $S$ the Bochner integral of $f$ over $S$.

## Idea

A scalar density reweights mass. A vector density can also record direction: contributions from disjoint regions can cancel even when the reference measure of each region is positive.

## Statements

- [Integrating a vector density over a measurable set](integrating-a-vector-density-over-a-measurable-s.md) — `MeasureTheory.withDensityᵥ_apply`.

## In Mathlib

- [`MeasureTheory.VectorMeasure.withDensity`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/MeasureTheory/VectorMeasure/WithDensityVec.lean#L45 "MeasureTheory.VectorMeasure.withDensity"): density relative to a vector measure using a continuous bilinear pairing.
