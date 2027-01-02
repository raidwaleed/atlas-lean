# Countably generated σ-algebras

A σ-algebra on $X$ is countably generated if some countable family of subsets of $X$ generates it: it is the smallest σ-algebra containing that family.

## Idea

The singletons generate the σ-algebra of all subsets of $\mathbb N$: each subset is a countable union of its singletons. The family of generators is countable even though the σ-algebra is not.

## Statements

- [A countable generating family](a-countable-generating-family.md) — `MeasurableSpace.CountablyGenerated`.

## In Mathlib

- [`Mathlib/MeasureTheory/MeasurableSpace/Card`: bounding the number of sets that a family generates](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/MeasureTheory/MeasurableSpace/Card.lean#L205 "MeasurableSpace.cardinal_measurableSet_le")
