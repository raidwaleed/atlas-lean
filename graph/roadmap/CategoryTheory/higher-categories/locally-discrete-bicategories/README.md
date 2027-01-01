# Locally discrete bicategories

A bicategory is locally discrete if every hom-category is discrete: a 2-cell can exist only between equal 1-cells, and then there is just the identity after identifying the endpoints.

## Idea

This constrains 2-cells, not 1-cells. The ordinary category of 1-cells can still contain nonidentity arrows.

## Statements

- [Locally discrete bicategories: definition](statement.md) (`CategoryTheory.Bicategory.IsLocallyDiscrete`)

## In Mathlib

- [Promote an ordinary functor to a pseudofunctor between the locally discrete bicategories](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Bicategory/Functor/LocallyDiscrete.lean#L116 "CategoryTheory.Functor.toPseudofunctor")
