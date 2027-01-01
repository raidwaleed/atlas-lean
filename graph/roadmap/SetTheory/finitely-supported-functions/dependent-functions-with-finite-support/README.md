# Dependent functions with finite support

For a family of types with a zero in each fibre, a dependently typed finitely supported function gives one element of each fibre and a truncated witness of a finite multiset of indices such that every index occurs in the multiset or has value zero. The particular witnessing multiset is not distinguished.

## Idea

Here the value type can change with the coordinate. The witness bounds the support and may contain redundant indices.

## Statements

- [Dependent functions with finite support (`DFinsupp`)](the-construction-in-detail.md).

## In Mathlib

- [Converting an ordinary finitely supported function to the constant-family case](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Finsupp/ToDFinsupp.lean#L74 "Finsupp.toDFinsupp").
