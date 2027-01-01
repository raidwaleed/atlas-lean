# Indexed tensor products of direct sums

For finitely many factors over a commutative semiring, suppose factor $i$ is the direct sum of modules $M_{ij}$ indexed by $j$. The tensor product of those direct sums is linearly equivalent to the direct sum over all choices $p$ of one index per factor, whose $p$th summand is the tensor product of the $M_{i,p(i)}$.

## Idea

This is the module version of expanding a product of sums: a term remembers one choice at every position, rather than one common choice for all positions.

## Statements

- [Expanding by choices of one summand per factor](expanding-by-choices-of-one-summand-per-factor.md) (`PiTensorProduct.ofDirectSumEquiv`)

## In Mathlib

- [`PiTensorProduct.ofDFinsuppEquiv`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/PiTensorProduct/DFinsupp.lean#L36 "PiTensorProduct.ofDFinsuppEquiv"): the expansion for dependent finitely supported functions.
- [`PiTensorProduct.ofFinsuppEquiv`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/PiTensorProduct/Finsupp.lean#L37 "PiTensorProduct.ofFinsuppEquiv"): the expansion for finitely supported functions.
