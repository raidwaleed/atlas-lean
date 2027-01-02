# Reconstruction from a reduced polynomial fraction

Let $K$ be a field. For every $f\in K(X)$, the quotient of its normalized numerator by its normalized denominator, viewed in $K(X)$, equals $f$.

## Idea

Think of reducing $X/X^2$ to $1/X$ over a field. The written pair of polynomials changes, but putting the reduced pair back into a quotient recovers the same rational function.

## Statements

- [The normalized numerator and denominator recover the fraction](recovering-a-rational-function.md) — `RatFunc.num_div_denom`.

## In Mathlib

- [The normalized denominator is monic](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/FieldTheory/RatFunc/Basic.lean#L954 "RatFunc.monic_denom")
