# Additivity of maps on homology

In a preadditive category, let $f,g:S\to T$ be morphisms between short complexes admitting homology. The map on homology induced by $f+g$ equals the sum of the maps induced by $f$ and $g$.

## Idea

The sum is taken componentwise before passing to cycles. Additivity means that this agrees with waiting to add until after the quotient defining homology.

## Statements

- [Additivity of maps on homology — statement](statement.md) (`CategoryTheory.ShortComplex.homologyMap_add`)

## In Mathlib

- [Pull a scalar through the induced map in a linear category (`CategoryTheory.ShortComplex.homologyMap_smul`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/ShortComplex/Linear.lean#L192 "CategoryTheory.ShortComplex.homologyMap_smul")
- [Compute sums of chain maps at a single degree (`HomologicalComplex.add_f_apply`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/Additive.lean#L63 "HomologicalComplex.add_f_apply")
