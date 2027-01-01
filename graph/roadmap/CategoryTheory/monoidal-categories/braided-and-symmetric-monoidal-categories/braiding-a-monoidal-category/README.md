# Braiding a monoidal category

On a monoidal category $C$, a braiding consists of isomorphisms $\beta_{X,Y}:X\otimes Y\cong Y\otimes X$ natural in both objects. The two hexagon laws say that crossing a tensor product in either argument agrees, up to associators, with crossing its factors successively.

## Idea

A crossing can be undone using its inverse. Nothing in these laws requires crossing back in the same direction to undo the first crossing; that is the additional symmetry condition.

## Statements

- [Braiding a monoidal category](statement.md) (`CategoryTheory.BraidedCategory`)

## In Mathlib

- Constructing a braiding from a natural isomorphism of bifunctors and its hexagons: [`CategoryTheory.BraidedCategory.ofBifunctor`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Monoidal/Braided/Multifunctor.lean#L242 "CategoryTheory.BraidedCategory.ofBifunctor").
- [The induced braiding on the opposite category reverses the inputs to the original crossing](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Monoidal/Braided/Opposite.lean#L28 "instBraidedCategoryOpposite").
- [Transporting the braiding along a category equivalence](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Monoidal/Braided/Transport.lean#L32 "CategoryTheory.Monoidal.Transported.instBraidedCategory").
