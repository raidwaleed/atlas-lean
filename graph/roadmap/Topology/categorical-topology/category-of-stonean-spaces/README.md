# Category of Stonean spaces

The category of Stonean spaces is the category of compact Hausdorff spaces that are extremally disconnected, meaning that the closure of every open set is open, with continuous maps as morphisms.

## Idea

Stonean spaces are the projective objects among compact Hausdorff spaces. The Stone–Čech compactification of a discrete set is Stonean, and it is the free Stonean space on that set.

## Statements

- [Stonean spaces (`Stonean`)](stonean-spaces.md)
- [The Stone–Čech compactification of a set is free (`Stonean.stoneCechAdjunction`)](the-stone-ech-compactification-of-a-set-is-free.md): Serves the main definition: it gives the free objects of the category.

## In Mathlib

- [The pullback of an open embedding between Stonean spaces is extremally disconnected](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/Stonean/Limits.lean#L45 "Stonean.extremallyDisconnected_pullback")
