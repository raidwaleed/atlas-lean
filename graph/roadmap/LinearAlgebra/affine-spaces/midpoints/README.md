# Midpoints

In an affine space over a ring in which two is invertible, the midpoint of $x$ and $y$ is the value of the affine line from $x$ to $y$ at the inverse of two: translate $x$ by $2^{-1}(y-x)$.

## Idea

The construction halves a displacement, not a point. It therefore does not depend on a choice of origin.

## Statements

- [Halfway along an affine line](halfway-along-an-affine-line.md) (`midpoint`)

## In Mathlib

- [`lineMap_inv_two`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/AffineSpace/MidpointZero.lean#L28 "lineMap_inv_two"): the line parameter for the midpoint over a characteristic-zero division ring.
