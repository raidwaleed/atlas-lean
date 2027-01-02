# Preservation of left Kan extensions

Given F:A → B, L:A → C and G:B → D, G preserves left Kan extensions of F along L if for every left Kan extension K:C → B with comparison α:F ⇒ K ∘ L, the composite G ∘ K, with comparison obtained by applying G to α, is a left Kan extension of G ∘ F along L.

## Idea

A functor can send a comparison map to another comparison map without preserving its universal property. Preservation asks that the mapped pair still represent the same extension problem in the new target.

## Statements

- [Preservation of left Kan extensions](statement.md) — `CategoryTheory.Functor.PreservesLeftKanExtension`.

## In Mathlib

- [Preservation of left Kan extensions by adjoints — `CategoryTheory.Adjunction.preservesLeftKanExtension`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Functor/KanExtension/AdjunctionPreserves.lean#L58 "CategoryTheory.Adjunction.preservesLeftKanExtension")
