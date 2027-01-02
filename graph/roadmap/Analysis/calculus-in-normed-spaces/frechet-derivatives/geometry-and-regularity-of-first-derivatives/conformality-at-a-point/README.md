# Conformality at a point

Let $X,Y$ be real normed spaces. A map $f:X→Y$ is conformal at $x$ when it has a Fréchet derivative at $x$ of the form $cI$, where $c$ is a nonzero real scalar and $I:X→Y$ is a linear isometry.

## Idea

To first order, the map multiplies all lengths by the same factor. The isometry need not preserve orientation or map onto the target.

## Statements

- [A conformal differential](a-conformal-differential.md) (`ConformalAt`)

## In Mathlib

- [Testing a known derivative by the inner products it scales](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/Conformal/InnerProduct.lean#L39 "conformalAt_iff") (`Conformal/InnerProduct`)
