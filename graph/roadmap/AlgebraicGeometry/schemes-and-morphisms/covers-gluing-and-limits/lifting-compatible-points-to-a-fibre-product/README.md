# Lifting compatible points to a fibre product

Let $f:X→S$ and $g:Y→S$ be morphisms of schemes. Whenever $x∈X$ and $y∈Y$ have the same image in $S$, there is a point of $X×_S Y$ whose projections are $x$ and $y$.

## Idea

The result is existence, not uniqueness. Matching the underlying points is necessary, but a point of the scheme fibre product can also record residue-field information.

## Statements

- [Lifting compatible points to a fibre product](statement.md) — `AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback`.

## In Mathlib

- [Fibre products exist for every pair of scheme maps with common target](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/AlgebraicGeometry/Pullbacks.lean#L487 "AlgebraicGeometry.Scheme.Pullback.instHasPullbacks")
