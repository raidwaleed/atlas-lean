# Shifts on a right derived functor

Suppose $L:C\to H$ localizes a class $W$ of arrows of $C$, $F:C\to D$, and $R:H\to D$ is right derived from $F$ along $L$ with comparison $F\to R L$. If the categories have shifts by an additive group, $W$ is compatible with them and $L,F$ commute with them, then $R$ carries coherent isomorphisms commuting with those shifts.

## Idea

Shifting before deriving and shifting the result give two derived extensions. Their common universal property produces the comparison isomorphism.

## Statements

- [Shifts on a right derived functor](statement.md) (`CategoryTheory.Functor.IsRightDerivedFunctor.commShift`)

## In Mathlib

- [The composition comparison for right derived functors commutes with shifts when the input comparisons do](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Functor/Derived/RightDerivedCompositionCommShift.lean#L65 "CategoryTheory.Functor.instCommShiftNatTransOfIsRightDerivedFunctorComp").
