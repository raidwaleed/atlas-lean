# Oriented area as a volume form

For an oriented two-dimensional real inner product space and vectors $x,y$, its bilinear area form evaluated at $(x,y)$ equals the oriented volume form evaluated on the ordered two-vector tuple $(x,y)$.

## Idea

The tuple retains the ordering: swapping the two vectors reverses the signed result, whereas the unsigned area of the parallelogram is unchanged.

## Statements

- [Signed area equals evaluation of the volume form](signed-area-equals-evaluation-of-the-volume-form.md) (`Orientation.areaForm_to_volumeForm`)

## In Mathlib

- [`Orientation.volumeForm_robust`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/InnerProductSpace/Orientation.lean#L199 "Orientation.volumeForm_robust") — computing the volume form in a positively oriented orthonormal basis (`Mathlib/Analysis/InnerProductSpace/Orientation`).
