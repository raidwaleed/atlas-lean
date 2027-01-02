# Pointwise detection of limits in a functor category

Let $J,K,C$ be categories and let $F$ be a $J$-diagram in the category of functors from $K$ to $C$. Fix a cone $c$ on $F$. If for each object $k$ of $K$ evaluating every functor and cone leg at $k$ gives a limiting cone in $C$, then $c$ is limiting in the functor category.

## Idea

The unique factorisations at each object give the components of a natural transformation. Naturality follows by comparing those components after composition with the limit projections.

## Statements

- [Evaluation functors jointly detect a limit](evaluation-functors-jointly-detect-a-limit.md) — `CategoryTheory.Limits.evaluationJointlyReflectsLimits`.

## In Mathlib

- [Filtered colimits in functor categories](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/FunctorCategory/Filtered.lean#L30 "CategoryTheory.Limits.instHasFilteredColimitsOfSizeFunctor")
- [Finite limits in functor categories](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/FunctorCategory/Finite.lean#L28 "CategoryTheory.Limits.instHasFiniteLimitsFunctor")
- [Element representatives in a pointwise colimit — `CategoryTheory.FunctorToTypes.jointly_surjective`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/FunctorToTypes.lean#L33 "CategoryTheory.FunctorToTypes.jointly_surjective")
- [Limits in a product category — `CategoryTheory.pi.coneOfConeEvalIsLimit`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Pi.lean#L79 "CategoryTheory.pi.coneOfConeEvalIsLimit")
- [The pointwise binary product of type-valued functors — `CategoryTheory.FunctorToTypes.binaryProductLimit`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Shapes/FunctorToTypes.lean#L79 "CategoryTheory.FunctorToTypes.binaryProductLimit")
