# Preservation of filtered colimits

Fix an object universe w and a morphism universe v. A functor preserves filtered colimits of these sizes if it preserves colimits of every shape J where J is filtered, its objects lie in w, and its morphisms lie in v.

## Idea

A directed union of sets is a filtered colimit. The power-set functor illustrates what can go wrong: a subset of the union can meet infinitely many stages without being contained in any one of them.

## Statements

- [Filtered colimit preservation at specified sizes](filtered-colimit-preservation-at-specified-sizes.md) — `CategoryTheory.Limits.PreservesFilteredColimitsOfSize`.

## In Mathlib

- [The subset-to-type functor preserves colimits of filtered or empty shape](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Set.lean#L31 "Set.instPreservesColimitsOfShapeFunctorToTypesOfIsFilteredOrEmpty")
