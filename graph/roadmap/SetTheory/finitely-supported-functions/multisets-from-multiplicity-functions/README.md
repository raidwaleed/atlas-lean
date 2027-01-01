# Multisets from multiplicity functions

A finitely supported natural-valued function determines a multiset by including each index with multiplicity equal to its value there. This is an additive map: zero gives the empty multiset and addition of functions gives multiset addition.

## Idea

Finite support ensures there are only finitely many distinct entries to repeat.

## Statements

- [Multisets from multiplicity functions (`Finsupp.toMultiset`)](the-construction-in-detail.md).

## In Mathlib

- [Encoding multiplicities of a multiset as a dependent finite-support function when equality is decidable](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/DFinsupp/Multiset.lean#L51 "Multiset.toDFinsupp").
