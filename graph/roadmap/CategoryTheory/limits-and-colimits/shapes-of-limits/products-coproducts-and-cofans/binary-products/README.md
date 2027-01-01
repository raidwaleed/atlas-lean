# Binary products

Two objects X and Y of a category have a binary product if their discrete two-object diagram has a limit: there is an object with projections to X and Y such that every pair of arrows from a common source to X and Y factors through a unique arrow to that object.

## Idea

The product of two sets has an element for each ordered pair. The projections recover the two entries, while the universal property assembles a pair of functions into one function to the product.

## Statements

- [Existence of the product of two objects](existence-of-the-product-of-two-objects.md) — `CategoryTheory.Limits.HasBinaryProduct`.

## In Mathlib

- [Cones on the binary product diagram](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryFan.lean#L39 "CategoryTheory.Limits.BinaryFan")
- [The binary product comparison map](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/ProdComparison.lean#L50 "CategoryTheory.Limits.prodComparison")
- [The two indices of a binary diagram](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/WalkingPair.lean#L36 "CategoryTheory.Limits.WalkingPair")
