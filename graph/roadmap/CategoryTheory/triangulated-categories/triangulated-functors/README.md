# Triangulated functors

Let C and D be pretriangulated categories and F:C → D a functor equipped with coherent commutation isomorphisms for the integer shifts. F is triangulated when each distinguished triangle of C becomes a distinguished triangle of D after applying F to its arrows and using the shift comparison on the last arrow.

## Idea

The last arrow of an image triangle initially ends at the image of a shift. The chosen comparison with the shift of the image supplies the correct target for a triangle.

## Statements

- [Preservation of distinguished triangles](preservation-of-distinguished-triangles.md) — `CategoryTheory.Functor.IsTriangulated`.

## In Mathlib

- [Triangulatedness for a right adjoint](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Triangulated/Adjunction.lean#L58 "CategoryTheory.Adjunction.isTriangulated_rightAdjoint")
