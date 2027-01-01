# Chosen base change along a morphism

For an arrow $f:Y\to X$ in a category, chosen pullback data along $f$ consist of a functor from the slice over $X$ to the slice over $Y$, together with an adjunction exhibiting this functor as right adjoint to postcomposition by $f$.

## Idea

A choice on individual objects is not the whole package: it must be functorial, and the adjunction relates maps before and after changing base.

## Statements

- [Chosen base change along a morphism: definition](statement.md) (`CategoryTheory.ChosenPullbacksAlong`)

## In Mathlib

- [Base change in slice categories (`pullback`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Comma/Over/Pullback.lean#L62 "CategoryTheory.Over.pullback")
