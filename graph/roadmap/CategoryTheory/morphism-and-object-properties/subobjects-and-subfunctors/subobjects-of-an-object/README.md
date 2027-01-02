# Subobjects of an object

For an object $X$ of a category, a subobject is an isomorphism class of monomorphisms into $X$. Two such monomorphisms represent the same class when an isomorphism between their domains commutes with the maps to $X$. The order is factorisation over $X$.

## Idea

The domain alone does not specify a subobject: two copies of the same object can sit inside $X$ in different ways.

## Statements

- [Subobjects of an object: definition](statement.md) (`CategoryTheory.Subobject`)

## In Mathlib

- [Bundle a monomorphism into a fixed target before passing to subobject classes](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Subobject/MonoOver.lean#L66 "CategoryTheory.MonoOver")
- [Test whether an arrow factors through a specified subobject](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Subobject/FactorThru.lean#L60 "CategoryTheory.Subobject.Factors")
- [Project a subobject of a structured arrow to its variable endpoint when the base has finite limits and the functor preserves them](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Subobject/Comma.lean#L55 "CategoryTheory.StructuredArrow.projectSubobject")
- [Represent equalizers as subobjects; the module also treats kernels and images](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Subobject/Limits.lean#L63 "CategoryTheory.Limits.equalizerSubobject")
