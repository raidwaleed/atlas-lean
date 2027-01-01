# Homology detects derived isomorphisms

In the chosen derived category of an abelian category, a morphism is an isomorphism if and only if it induces an isomorphism on homology in every integer degree.

## Idea

The cone measures the failure of a morphism to be invertible. When the map is an isomorphism on homology, the cone has zero homology and becomes zero in the derived category.

## Statements

- [The homology test for invertibility](the-homology-test-for-invertibility.md) — `DerivedCategory.isIso_iff`.

## In Mathlib

- [The homological functor in a single degree](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/HomotopyCategory/HomologicalFunctor.lean#L37 "HomotopyCategory.instIsHomologicalIntUpHomologyFunctor")
