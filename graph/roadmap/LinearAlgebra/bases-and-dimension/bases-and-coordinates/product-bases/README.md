# Product bases

Given bases of two modules over the same semiring, their product module has a basis indexed by the disjoint union of the index sets. It sends an index from the first basis to its vector in the first factor and zero in the second, and an index from the second basis to zero in the first factor and its vector in the second.

## Idea

Each coordinate in a pair can be expanded separately. The disjoint union keeps the coefficient families apart even if the original bases used the same labels.

## Statements

- [Coordinates on a product of modules](coordinates-on-a-product-of-modules.md)

## In Mathlib

- [`Module.Free.directSum`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/DirectSum/Basis.lean#L34 "Module.Free.directSum"): Freeness of a direct sum with free summands.
