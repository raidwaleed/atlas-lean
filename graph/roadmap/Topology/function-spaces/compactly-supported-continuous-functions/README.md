# Compactly supported continuous functions

For topological spaces $\alpha$ and $\beta$ with a zero in $\beta$, a compactly supported continuous function is a continuous function $f:\alpha\to\beta$ whose support, the closure of the set where $f$ is nonzero, is compact.

## Idea

These are the test functions of measure theory: integrating against them determines a Radon measure, as in the Riesz–Markov–Kakutani theorem.

## Statements

- [Compactly supported continuous functions (`CompactlySupportedContinuousMap`)](compactly-supported-continuous-functions.md)

## In Mathlib

- [The compactly supported bounded continuous functions into a normed ring form a two-sided ideal](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/ContinuousMap/BoundedCompactlySupported.lean#L27 "compactlySupported")
