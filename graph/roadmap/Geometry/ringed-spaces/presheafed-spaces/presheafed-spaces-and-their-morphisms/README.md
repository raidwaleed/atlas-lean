# Presheafed spaces and their morphisms

For any category $C$, a $C$-valued presheafed space consists of a topological space $X$ and a functor assigning an object of $C$ to every open of $X$, contravariantly in inclusions. No gluing condition is required.

## Idea

A morphism has two directions to keep track of. Its continuous map sends points forward. On an open set of the target, its other component takes sections back to the inverse image of that open in the source.

## Statements

- [A space with a presheaf](space-with-a-presheaf.md) — the underlying space and its restriction maps.
- [A morphism of presheafed spaces](morphism.md) — the direction of the map on sections.
- [When the two parts of a morphism are invertible](isomorphism-from-components.md) — a sufficient condition for an isomorphism.

## In Mathlib

- [Restriction along an open embedding](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Geometry/RingedSpace/PresheafedSpace.lean#L264 "AlgebraicGeometry.PresheafedSpace.restrict").
- [Global sections as a contravariant functor](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Geometry/RingedSpace/PresheafedSpace.lean#L364 "AlgebraicGeometry.PresheafedSpace.Γ").
