# Kernels of deterministic maps

For a measurable map $f:X\to Y$, the deterministic kernel sends each input $x$ to the Dirac measure at $f(x)$.

## Idea

For a measurable output event the resulting mass is either zero or one: all that matters is whether the prescribed output lies in that event.

## Statements

- [Point masses along a measurable map](point-masses-along-a-measurable-map.md) (`ProbabilityTheory.Kernel.deterministic`)

## In Mathlib

- [`ProbabilityTheory.Kernel.IsDeterministic.exists_eq_deterministic`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Probability/Kernel/Deterministic.lean#L109 "ProbabilityTheory.Kernel.IsDeterministic.exists_eq_deterministic"): representing a deterministic kernel by a measurable map.
