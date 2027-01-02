# Object properties

For a collection of objects $C$ equipped with morphisms, identities and composition, an object property assigns a proposition to each object of $C$. No compatibility with morphisms or isomorphisms is required.

## Idea

In sets one can test whether an object is literally a specified singleton. An isomorphic singleton need not pass that test.

## Statements

- [A predicate on objects](definition.md) (`CategoryTheory.ObjectProperty`)

## In Mathlib

- [Transport along an isomorphism](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/ObjectProperty/ClosedUnderIsomorphisms.lean#L36 "CategoryTheory.ObjectProperty.prop_of_iso")
- [Testing the two objects of a comma object](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/ObjectProperty/Comma.lean#L32 "CategoryTheory.ObjectProperty.comma")
- [Isomorphism closure of a union](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/ObjectProperty/CompleteLattice.lean#L46 "CategoryTheory.ObjectProperty.isoClosure_sup")
- [Membership of at least one zero object](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/ObjectProperty/ContainsZero.lean#L40 "CategoryTheory.ObjectProperty.ContainsZero")
- [Passing a property from a source to a target](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/ObjectProperty/InheritedFromHom.lean#L35 "CategoryTheory.ObjectProperty.InheritedFromSource")
- [The corresponding predicate on the opposite category](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/ObjectProperty/Opposite.lean#L34 "CategoryTheory.ObjectProperty.op")
