# Currying bifunctors

For categories $C,D,E$ there is an equivalence between the category of functors from $C$ to the functor category $[D,E]$ and the category of functors from $C\times D$ to $E$. Uncurrying evaluates the first functor at the two successive inputs; currying fixes the first coordinate of a functor on the product.

## Idea

The two descriptions organise exactly the same dependence on two variables, including how natural transformations vary in both.

## Statements

- [Currying bifunctors: definition](statement.md) (`CategoryTheory.Functor.currying`)

## In Mathlib

- [Curry or uncurry functors in three variables](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Functor/CurryingThree.lean#L35 "CategoryTheory.Functor.currying₃")
- [Curry or uncurry functors in four variables](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Functor/CurryingFour.lean#L36 "CategoryTheory.Functor.currying₄")
