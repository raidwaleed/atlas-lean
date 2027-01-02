# Vandermonde matrices

For $n$ elements $v_i$ of a commutative ring indexed from zero to $n-1$, the Vandermonde matrix has entry $(i,j)$ equal to $v_i^j$.

## Idea

For a polynomial of degree less than $n$, put its $n$ coefficients in a column in ascending order of degree, padding with zeros. Multiplication by the Vandermonde matrix evaluates it at every $v_i$ at once.

## Statements

- [Rows of successive powers](rows-of-successive-powers.md)

## In Mathlib

- [`Matrix.det_vandermonde`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Vandermonde.lean#L223 "Matrix.det_vandermonde"): its determinant is $\prod_{0\le i<j<n}(v_j-v_i)$.
