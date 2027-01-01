# Injective resolutions as augmented complexes

In a category with a zero object and zero morphisms, an injective resolution of an object $Z$ consists of a cochain complex $I$ indexed by the natural numbers, with injective terms and homology in every degree, and a quasi-isomorphism $Z[0]\to I$ from the complex with $Z$ in degree zero and zero elsewhere. A quasi-isomorphism induces isomorphisms on homology in every degree.

## Idea

The augmentation singles out the original object inside the cohomology; higher degrees are available to extend maps without changing that cohomology.

## Statements

- [Injective resolutions as augmented complexes](statement.md) (`CategoryTheory.InjectiveResolution`)

## In Mathlib

- In a preadditive category with a zero object, extend an injective resolution by zero from natural to integer cochain degrees: [`CategoryTheory.InjectiveResolution.cochainComplex`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/Injective/Extend.lean#L42 "CategoryTheory.InjectiveResolution.cochainComplex").
- In an abelian category, two injective resolutions of the same object have homotopy-equivalent underlying cochain complexes: [`CategoryTheory.InjectiveResolution.homotopyEquiv`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/Injective/Resolution.lean#L189 "CategoryTheory.InjectiveResolution.homotopyEquiv").
