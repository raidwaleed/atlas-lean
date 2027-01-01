# Contractibility and path connectedness of convex sets

In a real vector space with a topology making addition and scalar multiplication continuous, every nonempty convex set with its subspace topology is contractible: its identity map is homotopic to a constant map.

## Idea

Choose one point as an anchor. Sliding every other point towards it along the straight segment gives a single continuous deformation for all starting points.

## Statements

- [Contraction of a nonempty convex set](contraction-of-a-nonempty-convex-set.md) (`Convex.contractibleSpace`)

## In Mathlib

- [`Convex.isPathConnected`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Convex/PathConnected.lean#L87 "Convex.isPathConnected") — Joining two points of a nonempty convex set by a path (`Mathlib/Analysis/Convex/PathConnected`).
