# The homotopy category of complexes

For a preadditive category V and a complex shape c, the homotopy category has the homological complexes of shape c in V as objects and their maps modulo chain homotopy as morphisms. Identity maps and composition descend from those of complex maps.

## Idea

A contractible summand can be removed up to isomorphism in this category: the inclusion and projection compose to the identity in one order, and to a map homotopic to the identity in the other.

## Statements

- [Quotienting maps by homotopy](quotienting-maps-by-homotopy.md) — `HomotopyCategory`.

## In Mathlib

- [Single-degree objects in the homotopy category (`HomotopyCategory.singleFunctor`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/HomotopyCategory/SingleFunctors.lean#L119 "HomotopyCategory.singleFunctor")
