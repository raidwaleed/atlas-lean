# Finite generation and finite dimension of subspaces

For a submodule of a vector space over a division ring, being finitely generated is equivalent to being finite-dimensional as a vector space in its own right.

## Idea

Three vectors may span a plane even when one is a sum of the other two. Discarding that redundant generator leaves a basis but does not change the subspace.

## Statements

- [Finite generation and finite dimension](finite-generation-and-finite-dimension.md) (`Submodule.fg_iff_finiteDimensional`)

## In Mathlib

- [`LinearIndependent.cardinalMk_le_finrank`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Dimension/Finite.lean#L168 "LinearIndependent.cardinalMk_le_finrank"): bounding the size of an independent family by finite rank.
- [`Module.finrank`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Dimension/Finrank.lean#L65 "Module.finrank"): the natural-number rank obtained from cardinal rank.
