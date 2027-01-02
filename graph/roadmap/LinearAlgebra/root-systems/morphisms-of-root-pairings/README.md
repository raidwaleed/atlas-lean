# Morphisms of root pairings

A morphism of root pairings over the same ring consists of a forward linear map on weights, a backward linear map on coweights and a bijection of indices. The linear maps are adjoint for the two pairings. The weight map carries roots along the index bijection, and the coweight map carries coroots along its inverse.

## Idea

Think of a coweight as a measuring device for a weight. Measuring after the weight has been mapped must give the same scalar as first pulling the measuring device back.

## Statements

- [Maps preserving roots and coroots](maps-preserving-roots-and-coroots.md) (`RootPairing.Hom`)

## In Mathlib

- [`RootPairingCat`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/LinearAlgebra/RootSystem/RootPairingCat.lean#L45 "RootPairingCat"): bundled objects for the category of root pairings.
