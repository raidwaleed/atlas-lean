# Small classes of arrows

Fix a universe $w$ and a property $W$ of arrows in a category $C$. Form the type of triples $(X,Y,f)$ with $f:X\to Y$ satisfying $W$. The class $W$ is small in $w$ if this type is in bijection with a type in $w$; this counts arrows with their endpoints, not isomorphism classes of arrows.

## Idea

Each member includes its source and target. Bounding each individual hom-set would be a different size condition.

## Statements

- [Smallness measured in the arrow category](definition.md) (`CategoryTheory.MorphismProperty.IsSmall`)

## In Mathlib

- [Bounding the cardinality of the class](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/MorphismProperty/HasCardinalLT.lean#L33 "CategoryTheory.MorphismProperty.HasCardinalLT")
