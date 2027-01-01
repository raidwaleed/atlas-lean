# Localization functors

Let $W$ be a class of arrows in a category $C$. A functor $L:C\to D$ is a localization at $W$ if it sends every arrow of $W$ to an isomorphism and the induced functor from the category obtained by formally inverting $W$ to $D$ is an equivalence.

## Idea

If the chosen class consists only of identities, no new inverses are needed, so the identity functor is a localization. Merely sending the identities to isomorphisms would not by itself characterize this target.

## Statements

- [Localization functors](statement.md) (`CategoryTheory.Functor.IsLocalization`).

## In Mathlib

- [Functors that invert a class of arrows (`IsInvertedBy`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/MorphismProperty/IsInvertedBy.lean#L37 "CategoryTheory.MorphismProperty.IsInvertedBy")
- [Composing strict localization properties (`comp`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/Composition.lean#L40 "CategoryTheory.Localization.StrictUniversalPropertyFixedTarget.comp")
- [The canonical functor into the formal localization (`Q`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/Construction.lean#L102 "CategoryTheory.MorphismProperty.Q")
- [Constructing equivalences between localizations (`equivalence`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/Equivalence.lean#L47 "CategoryTheory.Localization.equivalence")
- [Choosing a localization with a prescribed hom universe (`HasLocalization`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/HasLocalization.lean#L56 "CategoryTheory.MorphismProperty.HasLocalization")
- [The opposite of a localization functor (`op`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/Opposite.lean#L58 "CategoryTheory.Functor.IsLocalization.op")
- [Comparing structured arrows in two models (`structuredArrowEquiv`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/StructuredArrow.lean#L46 "CategoryTheory.Localization.structuredArrowEquiv")
