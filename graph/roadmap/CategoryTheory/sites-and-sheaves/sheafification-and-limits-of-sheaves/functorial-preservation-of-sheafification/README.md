# Functorial preservation of sheafification

Given a site and a functor between two coefficient categories, preservation of sheafification means that postcomposition takes every local equivalence of presheaves to a local equivalence in the new coefficients. A local equivalence induces bijections on maps into every sheaf.

## Idea

This criterion makes sense without choosing an associated sheaf for each presheaf. It tests which arrows should become invisible after sheafification.

## Statements

- [Functorial preservation of sheafification](statement.md) — `CategoryTheory.GrothendieckTopology.PreservesSheafification`.

## In Mathlib

- [The comparison between sheafifying and changing coefficients — `CategoryTheory.GrothendieckTopology.sheafifyCompIso`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/CompatibleSheafification.lean#L55 "CategoryTheory.GrothendieckTopology.sheafifyCompIso")
- [When the coefficient functor preserves matching limits and cover-indexed colimits, plus commutes with that functor up to isomorphism — `CategoryTheory.GrothendieckTopology.plusCompIso`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/CompatiblePlus.lean#L75 "CategoryTheory.GrothendieckTopology.plusCompIso")
