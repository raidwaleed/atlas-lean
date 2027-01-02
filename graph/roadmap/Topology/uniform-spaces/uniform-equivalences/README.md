# Uniform equivalences

A uniform equivalence between uniform spaces $X$ and $Y$ is a bijection $f:X\to Y$ for which both $f$ and its inverse are uniformly continuous: in each direction, the inverse image of every target entourage under the map on pairs is a source entourage.

## Idea

With the ordinary distances, $x\mapsto x/(1+|x|)$ is a uniformly continuous homeomorphism from $\mathbb R$ onto $(-1,1)$. Its inverse sends a sequence tending to $1$ to an unbounded sequence, so it is not uniformly continuous. Unlike a homeomorphism, a uniform equivalence preserves completeness: the line is complete but the open interval is not.

## Statements

- [A bijection uniformly continuous in both directions (`UniformEquiv`)](a-bijection-uniformly-continuous-in-both-directi.md)

## In Mathlib

- [Uniform equivalences preserve and reflect completeness](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/UniformSpace/Equiv.lean#L223 "UniformEquiv.completeSpace_iff").
