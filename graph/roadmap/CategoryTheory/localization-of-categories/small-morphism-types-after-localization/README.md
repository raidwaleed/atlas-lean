# Small morphism types after localization

Let $X,Y$ be objects of a category $C$, let $W$ be a class of arrows, and write $Q$ for the formal localization at $W$. For a universe $w$, the localized morphisms from $X$ to $Y$ are $w$-small if $\operatorname{Hom}(QX,QY)$ is in bijection with a type in universe $w$.

## Idea

Formal zigzags can use intermediate objects in a large universe. A small set of representatives for their equivalence classes can still suffice to describe maps between two fixed objects.

## Statements

- [Small morphism types after localization](statement.md) (`CategoryTheory.Localization.HasSmallLocalizedHom`).

## In Mathlib

- [Shrinking the hom types of a locally small localization (`hasLocalizationOfLocallySmall`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/LocallySmall.lean#L39 "CategoryTheory.MorphismProperty.hasLocalizationOfLocallySmall")
- [Small hom types between shifted objects (`HasSmallLocalizedShiftedHom`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/SmallShiftedHom.lean#L50 "CategoryTheory.Localization.HasSmallLocalizedShiftedHom")
