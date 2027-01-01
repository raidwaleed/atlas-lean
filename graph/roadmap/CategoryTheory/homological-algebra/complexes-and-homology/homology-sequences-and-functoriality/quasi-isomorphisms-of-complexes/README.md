# Quasi-isomorphisms of complexes

In a category with zero morphisms, given a chain map between complexes of the same shape admitting homology in every degree, it is a quasi-isomorphism if for every degree its induced homology map is an isomorphism.

## Idea

The chain map itself need not be invertible. For example, adding an acyclic direct summand can change the terms without changing homology.

## Statements

- [Quasi-isomorphisms of complexes — definition](statement.md) (`QuasiIso`)

## In Mathlib

- [Use the induced map on a single short complex to test quasi-isomorphism (`CategoryTheory.ShortComplex.QuasiIso`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/ShortComplex/QuasiIso.lean#L35 "CategoryTheory.ShortComplex.QuasiIso")
- [Take retracts of quasi-isomorphisms between short complexes (`CategoryTheory.ShortComplex.quasiIso_of_retract`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/ShortComplex/Retract.lean#L31 "CategoryTheory.ShortComplex.quasiIso_of_retract")
