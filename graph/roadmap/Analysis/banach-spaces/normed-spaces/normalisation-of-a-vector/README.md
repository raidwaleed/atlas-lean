# Normalisation of a vector

In a real normed space, the normalisation of $x$ is $‖x‖^{-1}⋅x$, with the scalar inverse of zero taken to be zero.

## Idea

For a nonzero vector this changes its length to one while preserving its ray. The convention at zero makes normalisation a total function.

## Statements

- [Dividing by the length of a vector](dividing-by-the-length-of-a-vector.md) (`NormedSpace.normalize`)

## In Mathlib

- [Additivity of length for vectors on the same real ray](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Module/Ray.lean#L36 "SameRay.norm_add") (`Analysis/Normed/Module/Ray`)
- [A point of the unit sphere differs from its antipode](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Module/Ball/Action.lean#L195 "ne_neg_of_mem_unit_sphere") (`Analysis/Normed/Module/Ball/Action`)
