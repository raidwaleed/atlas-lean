# Solid norms

A norm on a lattice equipped with the structure of a normed additive commutative group is solid if $|x|≤|y|$ implies $‖x‖≤‖y‖$ for all $x,y$. Here $|x|=x\vee(-x)$ is the lattice supremum of $x$ and $-x$; it is not the real-valued norm.

## Idea

The order comparison is made before measuring size. In particular every point dominated in absolute value by an element of the centred unit ball stays in that ball.

## Statements

- [Norm monotonicity under absolute-value comparison](norm-monotonicity-under-absolute-value-compariso.md) (`HasSolidNorm`)

## In Mathlib

- [Thickening an upper set in a normed lattice](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Order/UpperLower.lean#L42 "IsUpperSet.thickening'") (`Analysis/Normed/Order/UpperLower`)
