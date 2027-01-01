# Degree of a rational function

Over a field, the integer degree of a rational function is the natural degree of its normalized numerator minus the natural degree of its normalized denominator, with the subtraction taken in $\mathbb Z$. The natural degree of the zero polynomial is taken to be zero.

## Idea

Unlike polynomial degree, this difference can record a denominator of larger degree than the numerator.

## Statements

- [The numerator–denominator degree difference](integer-degree.md) — `RatFunc.intDegree`.
- [Degree of a product of nonzero rational functions](product-degree.md) — computes the main degree for a product from the two factor degrees, assuming both factors are nonzero.

## In Mathlib

- [Degree of the zero rational function](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/FieldTheory/RatFunc/Degree.lean#L48 "RatFunc.intDegree_zero")
