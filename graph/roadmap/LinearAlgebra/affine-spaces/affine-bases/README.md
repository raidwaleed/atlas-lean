# Affine bases

An affine basis over a ring is an indexed family of points that is affinely independent and whose affine span is the entire space.

## Idea

No vertex is singled out as the origin. Choosing one turns the differences from it to the remaining basis points into coordinates for displacements.

## Statements

- [A spanning independent family of points](a-spanning-independent-family-of-points.md) (`AffineBasis`)

## In Mathlib

- [`AffineBasis.toMatrix`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/AffineSpace/Matrix.lean#L44 "AffineBasis.toMatrix"): writing the barycentric coordinates of a family as the rows of a matrix.
