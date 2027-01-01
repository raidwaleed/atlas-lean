# Detecting equality by limit projections

Let F be a diagram in a concrete category C and suppose the forgetful functor preserves its limit. For a limiting cone with vertex X, two elements of the underlying type of X are equal if their images under every cone leg agree.

## Idea

When the forgetful functor preserves the limit, the underlying cone is limiting in types. There, a compatible family is determined by all of its coordinates.

## Statements

- [The projections of a concrete limit separate elements](the-projections-of-a-concrete-limit-separate-ele.md) — `CategoryTheory.Limits.Concrete.isLimit_ext`.

## In Mathlib

- [The underlying type of a product — `CategoryTheory.Limits.Concrete.productEquiv`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Shapes/ConcreteCategory.lean#L59 "CategoryTheory.Limits.Concrete.productEquiv")
