# Colimit closure of an object class

Let $P$ be a class of objects in a category $C$, and let $J_i$ be a family of indexing categories. The colimit closure is the least class containing $P$ that contains all isomorphic copies of its members and contains every colimit of a diagram of shape $J_i$ whose values belong to the class, for each $i$.

## Idea

The diagram may use objects already obtained by taking colimits. This differs from taking just one colimit of objects of the original class.

## Statements

- [Generating a class by colimits](definition.md) (`CategoryTheory.ObjectProperty.colimitsClosure`)

## In Mathlib

- [Objects admitting one colimit presentation of a specified shape](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/ObjectProperty/ColimitsOfShape.lean#L134 "CategoryTheory.ObjectProperty.colimitsOfShape")
- [Restricting the sizes of the indexing categories](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/ObjectProperty/ColimitsCardinalClosure.lean#L40 "CategoryTheory.ObjectProperty.colimitsCardinalClosure")
