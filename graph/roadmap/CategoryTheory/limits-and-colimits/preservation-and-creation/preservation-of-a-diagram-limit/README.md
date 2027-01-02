# Preservation of a diagram limit

For a diagram K:J → C, a functor F:C → D preserves the limit of K if sending every leg and the vertex of any limiting cone on K through F produces a limiting cone on the composite diagram.

## Idea

The empty diagram is a useful test: its limit is a terminal object. A functor may pass this test without preserving the limit of a pair of objects, which asks it to preserve a binary product.

## Statements

- [Preserving a limit](preserving-a-limit.md) — `CategoryTheory.Limits.PreservesLimit`.

## In Mathlib

- [Comparison with the chosen limit — `CategoryTheory.preservesLimitIso`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Preserves/Limits.lean#L55 "CategoryTheory.preservesLimitIso")
- [Preservation as a property of objects in a functor category — `CategoryTheory.ObjectProperty.preservesLimit`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/ObjectProperty/FunctorCategory/PreservesLimits.lean#L38 "CategoryTheory.ObjectProperty.preservesLimit")
- [Turning colimit preservation into limit preservation by taking opposites — `CategoryTheory.Limits.preservesLimit_op`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Preserves/Opposites.lean#L34 "CategoryTheory.Limits.preservesLimit_op")
- [Joint detection of limiting cones — `CategoryTheory.JointlyReflectIsomorphisms.jointlyReflectsLimit`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Functor/ReflectsIso/Limits.lean#L37 "CategoryTheory.JointlyReflectIsomorphisms.jointlyReflectsLimit")
