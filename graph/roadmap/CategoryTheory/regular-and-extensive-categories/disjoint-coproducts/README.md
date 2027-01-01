# Disjoint coproducts

A family of objects has disjoint coproducts if, in every coproduct cocone for that family, every injection is monic, and for any two distinct indices the vertex of every pullback of their injections is initial. This condition does not itself require the coproduct or those pullbacks to exist.

## Idea

In sets the two inclusions into a disjoint union have empty intersection. The initial pullback in a category is the element-free way to express that same absence of overlap.

## Statements

- [Disjoint coproducts: definition](statement.md) (`CategoryTheory.Limits.CoproductDisjoint`)

## In Mathlib

- [Monomorphic coproduct inclusions (`MonoCoprod`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/MonoCoprod.lean#L49 "CategoryTheory.Limits.MonoCoprod")
