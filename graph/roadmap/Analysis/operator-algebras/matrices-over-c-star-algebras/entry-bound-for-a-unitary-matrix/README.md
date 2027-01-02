# Entry bound for a unitary matrix

Let $U$ be a square unitary matrix indexed by a finite type with decidable equality over a real- or complex-like field. Every entry satisfies $‖U_{ij}‖≤1$. The indices $i,j$ belong to the common row and column index set; unitary means the conjugate transpose is a two-sided inverse.

## Idea

A column of a unitary matrix has squared norm one. The squared norm of any one of its entries cannot exceed that sum.

## Statements

- [Each entry of a unitary matrix has norm at most one](each-entry-of-a-unitary-matrix-has-norm-at-most.md) (`entry_norm_bound_of_unitary`)

## In Mathlib

- [The matrix type used for C⋆ norms on rectangular and square matrices](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/CStarAlgebra/CStarMatrix.lean#L48 "CStarMatrix") (`Analysis/CStarAlgebra/CStarMatrix`)
