# Multiplicative indicators

Let f take values in a type with a distinguished element 1, and let S be a subset of its domain. The multiplicative indicator of f on S agrees with f on S and is 1 off S.

## Idea

In a monoid, taking the product of an ordered list of indicator values drops the factors indexed outside the set. For functions into a type with a distinguished zero, the zero-valued indicator instead agrees with $f$ on $S$ and is $0$ off $S$.

## Statements

- [Multiplicative indicators](statement.md) — `Set.mulIndicator`.

## In Mathlib

- [Multiplicative indicators turn disjoint unions into pointwise products — `Set.mulIndicator_union_of_disjoint`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Group/Indicator.lean#L72 "Set.mulIndicator_union_of_disjoint")
- [Zero-valued indicators distribute over pointwise multiplication — `Set.indicator_mul`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/GroupWithZero/Indicator.lean#L33 "Set.indicator_mul")
