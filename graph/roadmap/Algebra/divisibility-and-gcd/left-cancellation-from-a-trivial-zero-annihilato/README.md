# Left cancellation from a trivial zero annihilator

Let k belong to a ring not assumed unital or associative. If kx = 0 implies x = 0 for every x, then left multiplication by k is injective.

## Idea

Apply the hypothesis to the difference of two elements with the same image under multiplication by k.

## Statements

- [Left cancellation from a trivial zero annihilator](statement.md) — `isLeftRegular_of_non_zero_divisor`.

## In Mathlib

- [Left regularity of zero is equivalent to the ambient type being subsingleton — `isLeftRegular_zero_iff_subsingleton`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/GroupWithZero/Regular.lean#L38 "isLeftRegular_zero_iff_subsingleton")
- [For an element that commutes with every element, left regularity is equivalent to two-sided regularity — `Commute.isRegular_iff`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Regular/Basic.lean#L52 "Commute.isRegular_iff")
