# The coordinate matrix of a vector family

Given a basis $(b_i)$ of a module over a commutative semiring and an indexed family $(v_j)$ in that module, the coordinate matrix has entry $(i,j)$ equal to the $i$th basis coefficient of $v_j$.

## Idea

For a second basis the same array is a change-of-basis matrix. For a dependent family the definition still makes sense, though the array need not be invertible.

## Statements

- [Putting each vector's coordinates in a column](putting-each-vector-s-coordinates-in-a-column.md) (`Module.Basis.toMatrix`)
- [Inverting a change of basis matrix](inverting-a-change-of-basis-matrix.md)

## In Mathlib

- [`LinearMap.toMatrix_transpose`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Matrix/Dual.lean#L35 "LinearMap.toMatrix_transpose"): transposing the coordinate matrix for the dual map.
- [`Matrix.mulVecBilin`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Matrix/ToLin.lean#L117 "Matrix.mulVecBilin"): the bilinear matrix–column action underlying coordinate formulas.
