# Extending finite coordinate data by zero

For a finite set $S$ of indices and a type with zero, values specified for each member of $S$ extend to a finitely supported function. It takes the specified value on $S$ and is zero elsewhere.

## Idea

For example, prescribing values three and zero at two indices produces a function with just one nonzero entry. The finite set on which values are prescribed need not itself be the support.

## Statements

- [Extending finite coordinate data by zero (`Finsupp.indicator`)](the-construction-in-detail.md).

## In Mathlib

- [Concentrating a given value at just one coordinate](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Finsupp/Single.lean#L50 "Finsupp.single").
