# Outer measures

An outer measure on a set $X$ assigns each subset a value in $[0,∞]$. It gives the empty set value zero and is monotone under inclusion. For each sequence of pairwise disjoint sets, the value of their union is at most the sum of their values.

## Idea

Unlike a measure on a σ-algebra, an outer measure can be evaluated on every subset. Its axiom bounds a union from above; it does not require equality even when the sets are disjoint.

## Statements

- [A subadditive size on all subsets](a-subadditive-size-on-all-subsets.md) — `MeasureTheory.OuterMeasure`.

## In Mathlib

- [`Mathlib/MeasureTheory/OuterMeasure/Operations`: suprema of outer measures evaluated on a set](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/MeasureTheory/OuterMeasure/Operations.lean#L170 "MeasureTheory.OuterMeasure.sSup_apply")
