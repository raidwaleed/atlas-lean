# Testing the sheaf condition on one-hypercovers

Let J be a Grothendieck topology and H a family of one-hypercovers generating it: every covering sieve contains the degree-zero sieve of a member above the same object. A category-valued presheaf P is a sheaf exactly when for every member E the canonical multifork of P on E is limiting. This multifork compares local values on the first cover with their two restrictions on each chosen overlap.

## Idea

The objects over the overlaps need only cover the overlap data. Choosing these objects can make the compatibility equations easier to test than working with every refinement separately.

## Statements

- [Testing the sheaf condition on one-hypercovers](statement.md) — `CategoryTheory.GrothendieckTopology.OneHypercoverFamily.isSheaf_iff`.

## In Mathlib

- [Refinements in both directions whose composites are homotopic to the identities give equivalent limiting multiforks — `CategoryTheory.PreOneHypercover.Homotopy.isLimitMultiforkEquiv`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/Hypercover/Homotopy.lean#L111 "CategoryTheory.PreOneHypercover.Homotopy.isLimitMultiforkEquiv")
- [Degree-zero pieces and the two projections from degree-one pieces — `CategoryTheory.PreOneHypercover`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/Hypercover/One.lean#L48 "CategoryTheory.PreOneHypercover")
- [Strong gluing for a type-valued presheaf makes the pre-one-hypercover multifork limiting — `CategoryTheory.PreOneHypercover.IsStronglySheafFor.isLimitMultifork`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/Hypercover/SheafOfTypes.lean#L153 "CategoryTheory.PreOneHypercover.IsStronglySheafFor.isLimitMultifork")
