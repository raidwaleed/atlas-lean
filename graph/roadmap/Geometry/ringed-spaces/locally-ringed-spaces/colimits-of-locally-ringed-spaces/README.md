# Colimits of locally ringed spaces

Every diagram of locally ringed spaces indexed by a small category has a colimit in locally ringed spaces. In other words, it has a compatible family of maps to a locally ringed space through which every other compatible family factors uniquely.

## Idea

The two basic constructions are the coproduct, which assembles a family, and the coequalizer, which imposes identifications. Here one can form both in ringed spaces and retain the local condition on stalks.

## Statements

- [Existence of small colimits](small-colimits.md)
- [The coproduct of a family](coproduct.md)
- [The coequalizer of a parallel pair](coequalizer.md)
- [Passing to ringed spaces preserves colimits](forgetting-locality.md)
- [The empty locally ringed space is initial](empty-space.md)

## Background

- [Morphisms of locally ringed spaces](../morphisms/README.md)

## In Mathlib

- [The stalk maps of the ringed-space coequalizer projection are local](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Geometry/RingedSpace/LocallyRingedSpace/HasColimits.lean#L219 "AlgebraicGeometry.LocallyRingedSpace.HasCoequalizer.coequalizer_π_stalk_isLocalHom")
