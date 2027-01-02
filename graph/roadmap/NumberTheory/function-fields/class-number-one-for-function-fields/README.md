# Class number one for function fields

Let $k$ be a finite field and $K$ a finite separable extension of $k(X)$, with its $k[X]$-algebra structure compatible with $k[X]\to k(X)\to K$. Put $A$ equal to the integral closure of $k[X]$ in $K$. The class number of $K$, the cardinality of the ideal class group of $A$, equals one if and only if every ideal of $A$ is principal.

## Idea

The class group forgets the choice of a principal factor in a fractional ideal. A nonprincipal ideal would therefore give a class different from the identity.

## Statements

- [Principality of ideals in the function-field integer ring](principality-of-ideals-in-the-function-field-int.md) — `FunctionField.classNumber_eq_one_iff`.

## In Mathlib

- [`FunctionField.classNumber`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/ClassNumber/FunctionField.lean#L52 "FunctionField.classNumber") — definition using the ideal class group.
