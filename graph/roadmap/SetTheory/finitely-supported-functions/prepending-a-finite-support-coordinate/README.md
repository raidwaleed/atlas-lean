# Prepending a finite-support coordinate

For a type with zero, a value $y$ and a finitely supported function $s$ on the first $n$ natural indices, prepending gives a finitely supported function on $n+1$ indices with value $y$ at zero and value $s(i)$ at $i+1$.

## Idea

Prepending zero to the vector $(2,0)$ gives $(0,2,0)$. No new nonzero value was added, but its old index zero has become index one.

## Statements

- [Prepending a finite-support coordinate (`Finsupp.cons`)](the-construction-in-detail.md).

## In Mathlib

- [Restricting a function on optional indices to its present coordinates](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Data/Finsupp/Option.lean#L55 "Finsupp.some").
