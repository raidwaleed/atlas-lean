# Regular and singular cardinals

A cardinal $c$ is regular when it is at least countably infinite and $c$ is at most the cofinality of the least ordinal of cardinality $c$.

## Idea

That cofinality cannot exceed $c$, so regularity amounts to equality in the infinite case. An infinite cardinal with smaller cofinality is singular.

## Statements

- [Regularity of an infinite cardinal (`Cardinal.IsRegular`)](regularity-of-an-infinite-cardinal.md).

## In Mathlib

- [The cofinality equals the original regular cardinal](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/SetTheory/Cardinal/Regular.lean#L50 "Cardinal.IsRegular.cof_ord").
