# Immersions of schemes

A scheme map $f:X→Y$ is an immersion when it identifies the underlying space of $X$ homeomorphically with a locally closed subset of $Y$ (an intersection of an open and a closed subset), and for every point $x$ the local-ring map from the stalk at $f(x)$ to the stalk at $x$ is surjective.

## Idea

The embedding condition controls the points and their topology. Surjectivity on local rings imposes the scheme-theoretic condition; local closedness distinguishes immersions from preimmersions.

## Statements

- [The immersion condition](the-immersion-condition.md) — `AlgebraicGeometry.IsImmersion`.

## In Mathlib

- [Preimmersions without the locally closed range condition](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/AlgebraicGeometry/Morphisms/Preimmersion.lean#L34 "AlgebraicGeometry.IsPreimmersion")
- [Surjectivity on stalks](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/AlgebraicGeometry/Morphisms/SurjectiveOnStalks.lean#L40 "AlgebraicGeometry.SurjectiveOnStalks")
