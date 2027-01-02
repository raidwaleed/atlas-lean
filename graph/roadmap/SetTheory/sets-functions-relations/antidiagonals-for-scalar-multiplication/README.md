# Antidiagonals for scalar multiplication

Given an operation taking a scalar and a point to another point, sets $S$ of scalars and $T$ of points, and a point $p$, the antidiagonal consists of all pairs $(g,x)$ in $S$ times $T$ with $g$ acting on $x$ to give $p$. No action laws are required.

## Idea

Fixing the output selects a fibre of the operation on the Cartesian product.

## Statements

- [Definition of antidiagonals for scalar multiplication (`Set.smulAntidiagonal`)](definition-of-antidiagonals-for-scalar-multiplic.md).
- [Finite antidiagonals for an order-preserving and reflecting operation (`Set.SMulAntidiagonal.finite_of_isPWO`)](finite-antidiagonals-for-an-order-preserving-and-reflecting-operation.md).

## In Mathlib

- [The antidiagonal of multiplication consists of factorizations with prescribed factor sets](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Set/MulAntidiagonal.lean#L30 "Set.mulAntidiagonal").
