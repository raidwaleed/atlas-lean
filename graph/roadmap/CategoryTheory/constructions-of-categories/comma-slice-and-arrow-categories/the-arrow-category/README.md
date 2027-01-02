# The arrow category

The arrow category of $C$ has the morphisms of $C$ as its objects. An arrow from $f:X\to Y$ to $g:X'\to Y'$ is a pair $(a:X\to X',b:Y\to Y')$ with $b\circ f=g\circ a$. Identities are pairs of identities, and composition composes the respective sides of the squares.

## Idea

This construction lets a statement about arrows and their commuting squares be made as a statement about objects and morphisms of a single category.

## Statements

- [The arrow category: definition](statement.md) (`CategoryTheory.Arrow`)

## In Mathlib

- [For a small category, the type of arrows is finite exactly when a finite category structure exists](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Comma/CardinalArrow.lean#L28 "CategoryTheory.Arrow.finite_iff")
- [Transport an invertibly commuting square of functors to a square of arrow categories](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Comma/CatCommSq.lean#L23 "CategoryTheory.Arrow.catCommSq")
