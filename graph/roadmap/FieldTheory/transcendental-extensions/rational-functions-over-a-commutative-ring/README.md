# Rational functions over a commutative ring

For a commutative ring $R$ with identity, a rational function in $X$ over $R$ is an element of the total ring of fractions of $R[X]$. Its denominators are polynomials that are not zero divisors.

## Idea

Think of a denominator as something one must be able to cancel. The regularity test asks whether multiplying by it can erase a nonzero polynomial.

## Statements

- [Polynomial fractions with regular denominators](total-fractions.md) — `RatFunc`.

## In Mathlib

- [Equality by cross multiplication for nonzero denominators over a domain](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/FieldTheory/RatFunc/Defs.lean#L175 "RatFunc.mk_eq_mk")
