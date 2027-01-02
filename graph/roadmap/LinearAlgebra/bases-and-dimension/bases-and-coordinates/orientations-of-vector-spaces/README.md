# Orientations of vector spaces

Let $R$ be a partially ordered commutative semiring with strictly order-compatible ring operations, $M$ an $R$-module and $I$ an index type. An orientation with these indices is a ray in the module of $I$-indexed alternating multilinear forms on $M$ with values in $R$. Here a ray is a class of nonzero forms: two forms represent the same ray if positive scalar multiples of them agree.

## Idea

For top-degree forms over the reals, positive rescaling retains a choice of orientation. Changing a nonzero form to its negative reverses it.

## Statements

- [Orientations as rays of alternating forms](orientations-as-rays-of-alternating-forms.md)

## In Mathlib

- [`Complex.orientation`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Complex/Orientation.lean#L26 "Complex.orientation"): The orientation of the real plane underlying the complex numbers.
- [`SameRay`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Ray.lean#L45 "SameRay"): The positive-rescaling relation underlying a ray.
