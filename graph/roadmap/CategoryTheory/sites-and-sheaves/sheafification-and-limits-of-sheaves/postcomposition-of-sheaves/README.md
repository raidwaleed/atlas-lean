# Postcomposition of sheaves

Let J be a topology on C and F:A → B a functor. Assume postcomposing the underlying presheaf of any A-valued J-sheaf with F gives a B-valued J-sheaf. There is then a functor between the sheaf categories sending each sheaf to this composite and applying F componentwise to maps.

## Idea

The sections acquire new coefficients, while the base category and its covering sieves do not change.

## Statements

- [Postcomposition of sheaves](statement.md) — `CategoryTheory.sheafCompose`.

## In Mathlib

- [An adjunction between functors changing sheaf coefficients — `CategoryTheory.Sheaf.adjunction`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Sites/Adjunction.lean#L49 "CategoryTheory.Sheaf.adjunction")
