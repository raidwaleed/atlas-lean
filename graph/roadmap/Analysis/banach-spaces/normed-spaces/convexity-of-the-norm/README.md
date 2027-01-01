# Convexity of the norm

On any convex subset $S$ of a real seminormed space, the norm is a convex real-valued function. Thus $‖a x+b y‖≤a‖x‖+b‖y‖$ for $x,y∈S$ and $a,b≥0$ with $a+b=1$.

## Idea

The triangle inequality estimates the sum and homogeneity removes the two scalar factors. The condition on their sum puts the mixed point inside the original set.

## Statements

- [The norm is convex on a convex set](the-norm-is-convex-on-a-convex-set.md) (`convexOn_norm`)

## In Mathlib

- [Controlling diameter under scalar rescaling](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Module/Ball/Pointwise.lean#L34 "ediam_smul_le") (`Analysis/Normed/Module/Ball/Pointwise`)
- [Interaction of a norm maximum with translation](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Module/Extr.lean#L45 "IsMaxFilter.norm_add_self") (`Analysis/Normed/Module/Extr`)
