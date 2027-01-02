# Representable presheaves preserve limits

For a category C, an object X of C and a diagram F in the opposite of C, the representable presheaf sending Y to the hom set from Y to X preserves the limit of F.

## Idea

A limiting cone in $C^{\mathrm{op}}$ becomes a colimit cocone in $C$, with its own vertex $L$. By contrast, a compatible family of elements of the hom sets is a cocone with vertex $X$. The colimit property gives precisely one arrow $L\to X$ through which this family factors.

## Statements

- [A representable presheaf preserves a diagram limit](a-representable-presheaf-preserves-a-diagram-lim.md) — `CategoryTheory.yoneda_preservesLimit`.

## In Mathlib

- [Sections after applying a representable — `CategoryTheory.Limits.compYonedaSectionsEquiv`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Types/Yoneda.lean#L63 "CategoryTheory.Limits.compYonedaSectionsEquiv")
