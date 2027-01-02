# Shapes of homological complexes

A complex shape on an index type is a binary relation specifying the allowed directions of differentials. Each index has at most one successor in the relation and at most one predecessor. Neither is required to exist.

## Idea

On the natural numbers the downward chain shape has no successor for degree zero. This allows a complex to have an endpoint without a special object outside the indexing type.

## Statements

- [Shapes of homological complexes — definition](statement.md) (`ComplexShape`)

## In Mathlib

- [Exclude a differential from an index to itself (`ComplexShape.HasNoLoop`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/HasNoLoop.lean#L29 "ComplexShape.HasNoLoop")
