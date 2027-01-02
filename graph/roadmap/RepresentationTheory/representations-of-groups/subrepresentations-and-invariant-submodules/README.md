# Subrepresentations and invariant submodules

A subrepresentation of a monoid representation over a semiring is a submodule of its representation space such that for every monoid element the corresponding linear endomorphism takes its members back into that submodule.

## Idea

This closure lets the original action be restricted to a smaller space without projecting any vector back into it.

## Statements

- [A submodule closed under the action](a-module-closed-under-a-monoid-action.md) (`Subrepresentation`)

## In Mathlib

- [The sublattice of all submodules invariant under the operators of a representation (`Representation.invtSubmodule`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RepresentationTheory/Submodule.lean#L28 "Representation.invtSubmodule").
