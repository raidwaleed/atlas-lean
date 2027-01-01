# Transfinite presentations of an arrow

Let $J$ be a well-founded linear order with a least element and a successor operation. A transfinite presentation of $f:X\to Y$ of shape $J$ consists of a diagram on $J$ continuous at limit stages, an identification of its first object with $X$, and a colimit cocone with vertex $Y$. Its first leg, transported to $X$, must equal $f$.

## Idea

Successor maps describe individual attachments. Continuity fixes what happens at a limit stage, and the final cocone records which arrow the whole construction presents.

## Statements

- [Transfinite presentations of an arrow — definition](statement.md) (`CategoryTheory.TransfiniteCompositionOfShape`)

## In Mathlib

- [Restrict the successor maps of a presentation to a chosen class of morphisms](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/MorphismProperty/TransfiniteComposition.lean#L56 "CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape")
