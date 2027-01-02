# Dense functors and canonical colimits

A functor F:C → D is dense if for every Y in D the canonical cocone on the diagram indexed by arrows F(c) → Y, with value F(c) and leg the indexing arrow itself, exhibits Y as the colimit.

## Idea

The diagram includes every way an object in the image maps to the target. Its canonical cocone, not just some presentation as a colimit, is required to be universal.

## Statements

- [Dense functors and canonical colimits](statement.md) — `CategoryTheory.Functor.IsDense`.

## In Mathlib

- [Density at a particular object — `CategoryTheory.Functor.DenseAt`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Functor/KanExtension/DenseAt.lean#L52 "CategoryTheory.Functor.DenseAt")
