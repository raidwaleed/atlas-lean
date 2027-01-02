# The pullback condition for a commutative square

A commutative square in a category satisfies the pullback condition when its top left vertex, with its two outgoing arrows, is a pullback of the two arrows into the bottom right vertex. Thus every compatible pair of arrows into the other two vertices factors uniquely through the top left vertex.

## Idea

Commutativity only says that the two ways around this particular square agree. The pullback condition compares it with every other pair of arrows having the same composites.

## Statements

- [The pullback condition for a commutative square](statement.md) — `CategoryTheory.Square.IsPullback`.

## In Mathlib

- [Transport from a chosen pullback](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L62 "CategoryTheory.IsPullback.of_iso_pullback")
