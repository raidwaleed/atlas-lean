# Essentially small categories

Fix a universe. A category is essentially small relative to it if it is equivalent to some category whose object type and all hom-types are small in that universe.

## Idea

The original collection of objects need not fit the universe; what matters is the existence of an equivalent small model.

## Statements

- [Essentially small categories: definition](statement.md) (`CategoryTheory.EssentiallySmall`)

## In Mathlib

- [Compare a category with its universe lift by an equivalence](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Category/ULift.lean#L69 "CategoryTheory.ULift.equivalence")
- [A universe inequality is equivalent to essential surjectivity of the universe-lift functor on types](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/UnivLE.lean#L40 "UnivLE_iff_essSurj")
