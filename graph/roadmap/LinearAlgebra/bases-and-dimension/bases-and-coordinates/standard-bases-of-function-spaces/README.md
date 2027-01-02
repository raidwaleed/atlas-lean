# Standard bases of function spaces

For a finite index type and a semiring $R$, the $R$-module of functions from that type to $R$ has a basis indexed by the same type: the vector at $i$ takes value one at $i$ and zero at every other index.

## Idea

Reading one coordinate of a function gives the coefficient of its corresponding basis vector. Finite indexing ensures that every expansion has finite support.

## Statements

- [Coordinate vectors of a finite function space](coordinate-vectors-of-a-finite-function-space.md)

## In Mathlib

- [`Finsupp.basisSingleOne`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/Finsupp/VectorSpace.lean#L122 "Finsupp.basisSingleOne"): Single-coordinate basis vectors for finitely supported functions on an arbitrary index set.
