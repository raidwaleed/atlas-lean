# Additive functors

Let $F:C\to D$ be a functor between preadditive categories, so that parallel arrows can be added and composition is additive on each side. It is additive if for every pair of parallel arrows $f,g$ one has $F(f+g)=F(f)+F(g)$.

## Idea

The ordinary functor laws control one operation on arrows, composition. Additivity controls a different operation, which is defined only when the two arrows have the same source and target.

## Statements

- [Additive functors: definition](statement.md) — `CategoryTheory.Functor.Additive`.

## In Mathlib

- [Passing additivity from a left adjoint to its right adjoint (`right_adjoint_additive`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Adjunction/Additive.lean#L41 "CategoryTheory.Adjunction.right_adjoint_additive")
