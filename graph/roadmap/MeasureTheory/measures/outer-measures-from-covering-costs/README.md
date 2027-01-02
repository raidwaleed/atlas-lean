# Outer measures from covering costs

Let $X$ be a set. Suppose $m$ assigns a value in $[0,∞]$ to every subset of $X$, with $m(∅)=0$. Its induced outer measure assigns to $S$ the infimum of $∑_n m(E_n)$ over all sequences of subsets whose union contains $S$.

## Idea

Covering a set by itself shows that its induced outer measure is at most its original cost. Conversely, any outer measure bounded by $m$ is bounded by the cost of every countable cover, by countable subadditivity. The induced outer measure is therefore the largest outer measure bounded by $m$.

## Statements

- [A set function induces an outer measure by covers](a-set-function-induces-an-outer-measure-by-cover.md) — `MeasureTheory.OuterMeasure.ofFunction`.

## In Mathlib

- [`Mathlib/MeasureTheory/OuterMeasure/Induced`: starting with costs given only on an admissible family](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/MeasureTheory/OuterMeasure/Induced.lean#L163 "MeasureTheory.inducedOuterMeasure")
