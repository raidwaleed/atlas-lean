# The coimage-to-image comparison

Let $f:P\to Q$ be an arrow in a category with zero morphisms. Suppose its kernel and cokernel exist, the kernel of its cokernel projection exists, and the cokernel of its kernel inclusion exists. There is a canonical map from this last object (the coimage) to the kernel of the cokernel projection (the image).

## Idea

The kernel tells which part of the source must disappear; the cokernel tells which part of the target can receive the map. The comparison joins the two universal constructions without assuming it is invertible.

## Statements

- [The coimage-to-image comparison: definition](statement.md) — `CategoryTheory.Abelian.coimageImageComparison`.

## In Mathlib

- [Comparison of the coimage-to-image arrow with its functorial image (`iso`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Preserves/Shapes/AbelianImages.lean#L90 "CategoryTheory.Abelian.PreservesCoimageImageComparison.iso")
