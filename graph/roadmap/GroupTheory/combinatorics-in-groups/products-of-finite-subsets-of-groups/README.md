# Products of finite subsets of groups

Let $X$ have a binary multiplication and decidable equality. For finite subsets $S,T$ of $X$, their pointwise product is the finite set of values $st$ as $(s,t)$ runs over $S\times T$, with repeated values counted only once. Either input may be empty.

## Idea

An ordered pair contributes one product. If two pairs yield the same value, the finite set keeps it only once.

## Statements

- [Pointwise multiplication of finite sets](finite-set-product.md) — `Finset.mul`.
- [When a product attains the product of the sizes](no-collisions.md)

## In Mathlib

- [A nonzero left factor gives a lower bound under cancellation](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/GroupWithZero/Pointwise/Finset.lean#L33 "Finset.card_le_card_mul_left₀")
