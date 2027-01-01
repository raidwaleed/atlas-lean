# Equalizers of parallel arrows

A pair f,g:X → Y has an equalizer if the parallel-pair diagram has a limit. Equivalently there is an arrow e:E → X with f ∘ e = g ∘ e such that each h:T → X satisfying f ∘ h = g ∘ h factors uniquely through e.

## Idea

Equality of the two composites is what allows a map to factor through an equalizer. The wide version replaces the two arrows by an indexed family.

## Statements

- [Existence of an equalizer](existence-of-an-equalizer.md) — `CategoryTheory.Limits.HasEqualizer`.

## In Mathlib

- [Equalizers in the opposite category](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Shapes/Opposites/Equalizers.lean#L36 "CategoryTheory.Limits.hasEqualizers_opposite")
