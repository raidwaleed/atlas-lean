# Lax monoidal structures on functors

For a functor $F:C\to D$ of underlying categories of monoidal categories, a lax monoidal structure gives $I_D\to F(I_C)$ and maps $FX\otimes FY\to F(X\otimes Y)$ natural in both arguments. These maps respect the associators and both unitors, without a requirement of invertibility.

## Idea

The comparisons combine two images into the image of one tensor. This direction allows a monoid multiplication in $C$ to induce one on its image in $D$.

## Statements

- [Lax monoidal structures on functors](statement.md) (`CategoryTheory.Functor.LaxMonoidal`)
- [The oplax monoidal structure on a left adjoint](oplax-monoidal-structure-on-a-left-adjoint.md) (`CategoryTheory.Adjunction.leftAdjointOplaxMonoidal`)

## In Mathlib

- [Maps from the tensor unit form a lax monoidal functor to types](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Monoidal/Types/Coyoneda.lean#L27 "CategoryTheory.instLaxMonoidalObjOppositeFunctorTypeCoyonedaOpTensorUnit").
