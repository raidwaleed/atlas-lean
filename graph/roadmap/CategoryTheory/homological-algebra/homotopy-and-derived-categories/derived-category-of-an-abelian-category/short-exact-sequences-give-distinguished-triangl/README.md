# Short exact sequences give distinguished triangles

Let C be abelian with a chosen derived category and localization functor Q. For a short exact sequence of integer-graded cochain complexes X → Y → Z, the triangle Q(X) → Q(Y) → Q(Z) → Q(X)[1] with the induced first two arrows and the canonical connecting morphism is distinguished. Here [1] denotes the shift by one in the derived category.

## Idea

The connecting map supplies the third side of the triangle. Unlike a degreewise splitting, the statement needs no choices of splittings of the short exact sequence.

## Statements

- [The distinguished triangle of a short exact sequence](the-distinguished-triangle-of-a-short-exact-sequ.md) — `DerivedCategory.triangleOfSES_distinguished`.

## In Mathlib

- [The triangle obtained from a short exact sequence in a single degree (`CategoryTheory.ShortComplex.ShortExact.singleTriangle_distinguished`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/DerivedCategory/SingleTriangle.lean#L80 "CategoryTheory.ShortComplex.ShortExact.singleTriangle_distinguished")
