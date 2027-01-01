# Measurable automorphisms from group actions

Suppose a group $G$ acts on a measurable space $X$ and each fixed group element acts by a measurable map. For every $g∈G$, the map $x↦g⋅x$ is a measurable equivalence of $X$ with itself, with inverse $x↦g^{-1}⋅x$.

## Idea

The action by the inverse element provides both the inverse function and its measurability; a measurable structure on the group is not needed.

## Statements

- [Action by a fixed group element](action-by-a-fixed-group-element.md) — `MeasurableEquiv.smul`.

## In Mathlib

- [`Mathlib/MeasureTheory/Group/Pointwise`: images of measurable sets under a group element](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/MeasureTheory/Group/Pointwise.lean#L28 "MeasurableSet.const_smul")
