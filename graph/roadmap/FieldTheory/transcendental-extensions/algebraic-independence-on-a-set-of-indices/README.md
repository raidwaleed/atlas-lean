# Algebraic independence on a set of indices

A family in a commutative algebra is algebraically independent over the coefficient ring on a chosen set of indices if polynomial evaluation on that restricted family is injective.

## Idea

For a pair $(x_1,x_2)$ restricted to the index set $\{2\}$, a test polynomial may involve $x_2$ but not $x_1$.

## Statements

- [Testing independence on a subfamily](independence-on-indices.md) — `AlgebraicIndepOn`.

## In Mathlib

- [Restriction to a smaller index set](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RingTheory/AlgebraicIndependent/Defs.lean#L115 "AlgebraicIndepOn.mono")
