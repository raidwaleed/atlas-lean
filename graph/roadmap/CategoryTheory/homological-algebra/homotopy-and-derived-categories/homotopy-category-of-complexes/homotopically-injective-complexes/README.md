# Homotopically injective complexes

For an abelian category C, an integer-graded cochain complex L is K-injective if every cochain map from any acyclic cochain complex (one with zero homology in every degree) to L admits a homotopy to the zero map.

## Idea

For instance, a complex which is both acyclic and K-injective is contractible: apply the condition to its own identity map.

## Statements

- [The K-injective condition](the-k-injective-condition.md) — `CochainComplex.IsKInjective`.

## In Mathlib

- [Maps into a K-injective target after localization (`CochainComplex.IsKInjective.Qh_map_bijective`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/DerivedCategory/KInjective.lean#L44 "CochainComplex.IsKInjective.Qh_map_bijective")
