# Counting natural numbers below a bound

Given a decidable predicate on the natural numbers and a natural number $n$, the count is the number of natural numbers strictly below $n$ satisfying the predicate.

## Idea

The bound is excluded. Increasing it by one makes only the old bound eligible as a new element.

## Statements

- [Definition of counting natural numbers below a bound (`Nat.count`)](definition-of-counting-natural-numbers-below-a-b.md).

## In Mathlib

- [A count up to a finite bound is at most the cardinality of the whole predicate](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/SetTheory/Cardinal/NatCount.lean#L27 "Nat.count_le_cardinal").
