# Linear categories

For a semiring $R$ and a preadditive category $C$, an $R$-linear structure makes every hom group a left $R$-module. Composition respects multiplication by a scalar in each variable separately: for composable $f,g$, scaling either $f$ or $g$ by $r$ scales $g\circ f$ by $r$.

## Idea

Taking one arrow to be an identity shows how a scalar can act on an arrow from either its source or its target.

## Statements

- [Linear categories: definition](statement.md) — `CategoryTheory.Linear`.

## In Mathlib

- [The pointwise linear structure on a functor category (`functorCategoryLinear`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Linear/FunctorCategory.lean#L31 "CategoryTheory.functorCategoryLinear")
