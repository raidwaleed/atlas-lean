# Triangles in a category with shift

In a category with shifts by the integers, a triangle consists of three objects X, Y, Z and three arrows X → Y, Y → Z and Z → X[1], where X[1] denotes the shift of X by one.

## Idea

The last arrow returns to a shifted copy of the first object rather than to the object itself. No exactness or distinguishedness is imposed by the triangle data alone.

## Statements

- [The data of a triangle](the-data-of-a-triangle.md) — `CategoryTheory.Pretriangulated.Triangle`.

## In Mathlib

- [Rotating a triangle](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Triangulated/Rotate.lean#L53 "CategoryTheory.Pretriangulated.Triangle.rotate")
- [Shifting a triangle](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Triangulated/TriangleShift.lean#L49 "CategoryTheory.Pretriangulated.Triangle.shiftFunctor")
