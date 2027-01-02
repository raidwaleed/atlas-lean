# The algebraic dual of a module

For a module $M$ over a semiring $R$, its algebraic dual is the type of $R$-linear maps from $M$ to $R$.

## Idea

An element of the dual acts as a scalar-valued observation of a vector. No topology is involved, so no continuity condition is imposed.

## Statements

- [Linear functionals valued in the scalars](linear-functionals-valued-in-the-scalars.md) (`Module.Dual`)

## In Mathlib

- [`Module.Dual.baseChange`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Dual/BaseChange.lean#L43 "Module.Dual.baseChange"): transport of a functional along a base change.
- [`Module.dualProdDualEquivDual`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Dual/Lemmas.lean#L90 "Module.dualProdDualEquivDual"): comparing pairs of functionals with the dual of a product.
