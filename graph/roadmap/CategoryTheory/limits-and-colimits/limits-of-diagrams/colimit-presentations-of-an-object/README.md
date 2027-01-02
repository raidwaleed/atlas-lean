# Colimit presentations of an object

For a category J and an object X of C, a colimit presentation of X of shape J consists of a diagram D from J to C and a natural transformation from D to the constant diagram at X, together with a colimit structure on the resulting cocone.

## Idea

For a discrete two-object index, a presentation amounts to exhibiting the chosen object as a coproduct. Its two injections identify which summand supplies each piece of the presentation.

## Statements

- [The data of a colimit presentation](the-data-of-a-colimit-presentation.md) — `CategoryTheory.Limits.ColimitPresentation`.

## In Mathlib

- [Substitution of colimit presentations — `CategoryTheory.Limits.ColimitPresentation.bind`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Presentable/ColimitPresentation.lean#L126 "CategoryTheory.Limits.ColimitPresentation.bind")
