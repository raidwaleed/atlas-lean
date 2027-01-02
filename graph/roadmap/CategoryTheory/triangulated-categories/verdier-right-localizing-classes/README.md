# Verdier right-localizing classes

For object properties A and B in any category, A is Verdier right-localizing relative to B if each arrow f:X → Y with X in B and Y in A factors as X → Z → Y for an object Z in both A and B.

## Idea

If the two classes do not overlap, the condition forces there to be no arrows in the specified direction. At the other extreme, if the source already belongs to both classes, the identity at the source supplies the first leg.

## Statements

- [The right-localizing factorisation condition](the-right-localizing-factorisation-condition.md) — `CategoryTheory.ObjectProperty.IsVerdierRightLocalizing`.

## In Mathlib

- [Compatibility of localization with a triangulation](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/Triangulated.lean#L46 "CategoryTheory.MorphismProperty.IsCompatibleWithTriangulation")
