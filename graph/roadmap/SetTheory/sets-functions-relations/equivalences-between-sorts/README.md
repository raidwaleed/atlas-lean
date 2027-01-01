# Equivalences between sorts

An equivalence between sorts $A,B$ consists of a forward function and a backward function such that applying them in either order gives back the original element of the corresponding sort.

## Idea

With a forward map and inverse at hand, an element can be transported in either direction. For a permutation this means one can undo the reordering without guessing its input.

## Statements

- [Definition of equivalences between sorts (`Equiv`)](definition-of-equivalences-between-sorts.md).

## In Mathlib

- [Combining equivalences on complementary predicate pieces](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Logic/Equiv/Basic.lean#L57 "Equiv.subtypeCongr").
- [Boolean negation as a self-equivalence](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Logic/Equiv/Bool.lean#L23 "Equiv.boolNot").
