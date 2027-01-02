# Rescaling a basis by units

Given a basis $(v_i)$ of a module over a semiring $R$ and a choice of unit $u_i$ of $R$ for each index, there is a basis on the same index set with vector $u_i v_i$ at index $i$.

## Idea

The inverse unit reverses each rescaling. A nonunit would not in general preserve the ability to recover the original vector.

## Statements

- [Independent unit factors on the basis vectors](independent-unit-factors-on-the-basis-vectors.md)

## In Mathlib

- [`Module.Basis.mulOpposite`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Basis/MulOpposite.lean#L31 "Module.Basis.mulOpposite"): Transporting a basis through the linear equivalence with its multiplicative opposite.
