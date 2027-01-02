# The formal exponential series in an algebra

Let $A$ be a topological ring and an algebra over a field $K$. In the formal exponential series, the coefficient of degree $n$ maps an ordered tuple of $n$ algebra elements to their product in that order, scaled by the inverse in $K$ of $n!$. The degree-zero product is the unit; $n$ ranges over the natural numbers, $n!$ is viewed in $K$, and $0^{-1}=0$ if that factorial vanishes in $K$. This is a formal series, without a convergence hypothesis.

## Idea

On the diagonal, the coefficient becomes a scalar multiple of $x^n$. The word formal matters: these coefficients are defined before one asks where their sum converges.

## Statements

- [Factorial-scaled multilinear multiplication](factorial-scaled-multilinear-multiplication.md) (`NormedSpace.expSeries`)

## In Mathlib

- [Exponential of the nilpotent generator in the dual numbers](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Algebra/DualNumber.lean#L37 "DualNumber.exp_eps") (`Analysis/Normed/Algebra/DualNumber`)
- [First component of a term in a square-zero extension](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Algebra/TrivSqZeroExt.lean#L70 "TrivSqZeroExt.fst_expSeries") (`Analysis/Normed/Algebra/TrivSqZeroExt`)
- [Strict derivative at zero when the exponential series has positive radius](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/SpecialFunctions/Exponential.lean#L71 "hasStrictFDerivAt_exp_zero_of_radius_pos") (`Analysis/SpecialFunctions/Exponential`)
