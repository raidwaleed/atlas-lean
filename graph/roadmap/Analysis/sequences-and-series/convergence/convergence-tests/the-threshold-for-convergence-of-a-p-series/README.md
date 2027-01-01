# The threshold for convergence of a p-series

For real $p$, the real sequence $n↦1/n^p$ indexed by the naturals is summable if and only if $1<p$, with Mathlib’s total real-power and division conventions at zero.

## Idea

The initial term cannot affect convergence. The decisive comparison is between the large-index tail and the integral of a negative power.

## Statements

- [Reciprocal real powers on the natural numbers](reciprocal-real-powers-on-the-natural-numbers.md) (`Real.summable_one_div_nat_rpow`)

## In Mathlib

- [The complex-exponent summability criterion](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/PSeriesComplex.lean#L29 "Complex.summable_one_div_nat_cpow") (`Analysis/PSeriesComplex`)
