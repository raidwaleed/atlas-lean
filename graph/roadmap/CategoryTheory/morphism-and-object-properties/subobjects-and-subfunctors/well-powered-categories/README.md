# Well-powered categories

Fix a universe in which the hom-types of a category $C$ are small. The category is well-powered in that universe if, for each object $X$, the type of subobjects of $X$ is equivalent to a type in that universe.

## Idea

Only subobjects of one target at a time are counted, and isomorphic representatives of a subobject count once.

## Statements

- [Well-powered categories: definition](statement.md) (`CategoryTheory.WellPowered`)

## In Mathlib

- [A strict cardinal bound on the subobjects of the target of a mono also bounds those of its source](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Subobject/HasCardinalLT.lean#L29 "CategoryTheory.Subobject.hasCardinalLT_of_mono")
- [Identify subobjects of a type with subsets of its underlying set](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Subobject/Types.lean#L68 "Types.subobjectEquivSet")
