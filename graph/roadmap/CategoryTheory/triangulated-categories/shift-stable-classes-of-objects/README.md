# Shift-stable classes of objects

Let C have shifts S(a) indexed by an additive monoid A. An object property P is stable under these shifts if, for every a and every object X with P(X), the shifted object S(a)(X) also has P.

## Idea

For cochain complexes, the property of having cohomology in only finitely many degrees survives every integer shift. The property of having cohomology only in degree zero need not.

## Statements

- [Stability of an object property under shifts](stability-of-an-object-property-under-shifts.md) — `CategoryTheory.ObjectProperty.IsStableUnderShift`.

## In Mathlib

- [Shift stability of the closure under retracts](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/ObjectProperty/ClosureShift.lean#L29 "CategoryTheory.ObjectProperty.instIsStableUnderShiftRetractClosure")
- [Additivity of shifts on a full subcategory](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/ObjectProperty/ShiftAdditive.lean#L32 "CategoryTheory.ObjectProperty.instAdditiveFullSubcategoryShiftFunctor")
