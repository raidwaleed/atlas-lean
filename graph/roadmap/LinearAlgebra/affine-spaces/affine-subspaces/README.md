# Affine subspaces

An affine subspace over a ring is a set of points such that for any three members $p,q,r$ and any scalar $c$, translating $r$ by $c$ times the displacement vector $p-q$ from $q$ to $p$ gives another member. There is no requirement that the set contain a point.

## Idea

Subtracting the first two points gives a direction; the condition allows motion in that direction starting from the third. The empty set satisfies it as well.

## Statements

- [A subset closed under scaled differences](a-subset-closed-under-scaled-differences.md) (`AffineSubspace`)
- [Affine span of a set](affine-span-of-a-set.md) (`affineSpan`)

## In Mathlib

- [`AffineSubspace.pointwiseVAdd`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/AffineSpace/Pointwise.lean#L42 "AffineSubspace.pointwiseVAdd"): translation of a whole affine subspace by a vector.
