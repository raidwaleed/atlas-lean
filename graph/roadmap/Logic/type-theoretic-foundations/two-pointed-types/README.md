# Two-pointed types

A two-pointing of a type $A$ consists of an ordered pair $(a,b)$ of elements of $A$ together with a proof that $a$ and $b$ are different.

## Idea

The order remembers which point is first. Merely knowing that two distinct elements exist does not specify either one.

## Statements

- [Choosing two distinct points](choosing-two-distinct-points.md) (`TwoPointing`).

## In Mathlib

- [Nontriviality asserts the existence of distinct points without choosing a pair](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Basic/Nontrivial/Defs.lean#L35 "Nontrivial").
