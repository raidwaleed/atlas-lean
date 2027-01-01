# Homotopically projective complexes

For an abelian category C, an integer-graded cochain complex K is K-projective if every cochain map from K to any acyclic cochain complex (one with zero homology in every degree) admits a homotopy to the zero map.

## Idea

An acyclic K-projective complex is contractible: its identity is one of the maps to which the defining condition applies.

## Statements

- [The K-projective condition](the-k-projective-condition.md) — `CochainComplex.IsKProjective`.

## In Mathlib

- [Maps out of a K-projective source after localization (`CochainComplex.IsKProjective.Qh_map_bijective`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/DerivedCategory/KProjective.lean#L46 "CochainComplex.IsKProjective.Qh_map_bijective")
