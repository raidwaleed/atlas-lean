# Relations killed by localization

Let $R$ be a relation on parallel arrows in a category $C$, and let $W$ be a class of arrows of $C$. The relation factors through localization at $W$ when, for every pair of parallel arrows $f,g$ related by $R$, the images of $f$ and $g$ are equal in the localization at $W$.

## Idea

Suppose two arrows become equal after postcomposition with the same chosen denominator. Once that denominator is invertible it can be cancelled, so the original two arrows must then agree.

## Statements

- [Relations killed by localization](statement.md) (`HomRel.FactorsThroughLocalization`).

## In Mathlib

- [When the quotient functor is a localization (`isLocalization_functor`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/OfQuotient.lean#L69 "CategoryTheory.Quotient.isLocalization_functor")
