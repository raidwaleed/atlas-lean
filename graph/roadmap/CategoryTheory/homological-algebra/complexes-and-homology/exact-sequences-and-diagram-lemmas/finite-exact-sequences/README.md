# Finite exact sequences

In a category with zero morphisms, for a natural number $n$, a string of $n$ composable arrows is exact when every composite of two successive arrows is zero and every short complex formed by two successive arrows is exact at its middle object. There is no separate endpoint condition.

## Idea

For a string with only one arrow there is no middle object to test. When the category has a zero object, adjoining a zero endpoint can instead express monicity or epicity.

## Statements

- [Finite exact sequences — definition](statement.md) (`CategoryTheory.ComposableArrows.Exact`)
- [The cokernel and kernel in four consecutive terms of an exact sequence](cokernel-kernel-isomorphism-in-four-terms.md) (`CategoryTheory.ComposableArrows.Exact.cokerIsoKer`)

## In Mathlib

- [Factor the middle arrow of a four-term complex through the preceding cokernel and the following kernel (`CategoryTheory.ComposableArrows.IsComplex.cokerToKer`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/ExactSequenceFour.lean#L63 "CategoryTheory.ComposableArrows.IsComplex.cokerToKer")
