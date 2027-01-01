# Monomorphisms and the self-pullback diagonal

Let f:X → Y be a morphism for which the pullback of f along itself exists. The diagonal X → X ×ᵧ X, whose composites with both projections are the identity of X, is an isomorphism if and only if f is a monomorphism.

## Idea

The self-pullback tests two maps whose composites with f coincide. When f is monic they were already equal, so a single map into its domain carries all of the information.

## Statements

- [When the diagonal is invertible](when-the-diagonal-is-invertible.md) — `CategoryTheory.Limits.pullback.isIso_diagonal_iff`.

## In Mathlib

- [Preservation of monomorphisms from pullback preservation](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Constructions/EpiMono.lean#L33 "CategoryTheory.preserves_mono_of_preservesLimit")
- [The equality-of-projections test for monicity](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/EpiMono.lean#L45 "CategoryTheory.mono_iff_fst_eq_snd")
- [Monomorphisms after pullback](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Mono.lean#L56 "CategoryTheory.Limits.PullbackCone.mono_snd_of_is_pullback_of_mono")
