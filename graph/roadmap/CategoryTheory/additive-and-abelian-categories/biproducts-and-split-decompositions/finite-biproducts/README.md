# Finite biproducts

A category with zero morphisms has finite biproducts when for each natural number $n$ and every family of $n$ objects there exists a single object that is their product by its projections and their coproduct by its inclusions. Projection after inclusion gives the identity on matching indices and zero on distinct indices. The empty family is included.

## Idea

For the empty family the product is terminal and the coproduct is initial. Requiring the same vertex for both accounts for the zero object in the definition.

## Statements

- [Finite biproducts: definition](statement.md) — `CategoryTheory.Limits.HasFiniteBiproducts`.

## In Mathlib

- [Recognizing a finite biproduct when the sum of the coordinate projections followed by inclusions is the identity (`isBilimitOfTotal`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/Biproducts.lean#L85 "CategoryTheory.Limits.isBilimitOfTotal")
- [The map from a finite subsum into a coproduct as a sum of coordinate maps (`finiteSubcoproductsCocone_ι_app_eq_sum`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/LiftToFinset.lean#L38 "CategoryTheory.Limits.CoproductsFromFiniteFiltered.finiteSubcoproductsCocone_ι_app_eq_sum")
- [Recovering hom-set addition from binary biproducts (`addCommMonoidHomOfHasBinaryBiproducts`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/OfBiproducts.lean#L99 "CategoryTheory.SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts")
