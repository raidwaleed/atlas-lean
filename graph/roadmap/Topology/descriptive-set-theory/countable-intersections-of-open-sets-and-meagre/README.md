# Countable intersections of open sets and meagre sets

In a topological space, a set is a $G_\delta$ set when it is the intersection of a countable family of open sets.

## Idea

$G_\delta$ sets are the first step beyond open sets in the Borel hierarchy. Dense $G_\delta$ sets are residual, and complements of residual sets are the meagre sets of Baire category arguments.

## Statements

- [Countable intersections of open sets (`IsGδ`)](countable-intersections-of-open-sets.md)
- [Meagre sets (`IsMeagre`)](meagre-sets.md): Serves the main definition: it is the companion notion defined through countable intersections of dense open sets.

## In Mathlib

- [The points where a map into a pseudometrizable space is continuous form a Gδ set](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/GDelta/MetrizableSpace.lean#L54 "IsGδ.setOfPred_continuousAt")
