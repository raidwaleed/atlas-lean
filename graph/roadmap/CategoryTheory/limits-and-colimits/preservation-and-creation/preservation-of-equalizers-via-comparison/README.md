# Preservation of equalizers via comparison

Let $f,g:X\to Y$ be parallel arrows in $C$ and $G:C\to D$ a functor. An equalizer of $f,g$ is universal among arrows $e$ to $X$ with $f\circ e=g\circ e$. If the equalizers of $f,g$ and of $G(f),G(g)$ exist and $G$ preserves the limit of the parallel-pair diagram, there is a canonical isomorphism $G(\operatorname{eq}(f,g))\cong\operatorname{eq}(G(f),G(g))$.

## Idea

The arrow being tested is fixed by its composite with the equalizer inclusion. Limit preservation supplies the inverse through the same universal property.

## Statements

- [Comparing a mapped equalizer with an equalizer](comparing-a-mapped-equalizer-with-an-equalizer.md) — `CategoryTheory.Limits.PreservesEqualizer.iso`.

## In Mathlib

- [Preservation of a limiting multifork — `CategoryTheory.Limits.Multifork.isLimitMapOfPreserves`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Multiequalizer.lean#L81 "CategoryTheory.Limits.Multifork.isLimitMapOfPreserves")
