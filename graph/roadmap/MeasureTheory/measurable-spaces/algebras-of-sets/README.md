# Algebras of sets

A family of subsets of $X$ is an algebra of sets if it contains the empty set, contains the complement in $X$ of each of its members, and contains the union of every pair of members.

## Idea

The finite and cofinite subsets of $\mathbb N$ form an algebra of sets. They do not form a σ-algebra: the even numbers are a countable union of singletons but are neither finite nor cofinite.

## Statements

- [Closure conditions for a set algebra](closure-conditions-for-a-set-algebra.md) — `MeasureTheory.IsSetAlgebra`.

## In Mathlib

- [`Mathlib/MeasureTheory/SetSemiring`: rings of sets](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/MeasureTheory/SetSemiring.lean#L72 "MeasureTheory.IsSetRing")
- [`Mathlib/MeasureTheory/SetSemiring`: semirings of sets](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/MeasureTheory/SetSemiring.lean#L64 "MeasureTheory.IsSetSemiring")
