# Epimorphisms of condensed sets

A map $f:X\to Y$ of condensed sets is an epimorphism if and only if, for every compact Hausdorff test space $S$ and section $y$ of $Y$ over $S$, there is a surjective continuous map $p:T\to S$ from another compact Hausdorff test space and a section $x$ of $X$ over $T$ with $f_T(x)=p^*y$. Here $f_T$ is the map on sections over $T$, and $p^*y$ is restriction of $y$ along $p$.

## Idea

For a cover by two pieces one may get a lift on each piece but no agreement on their overlap. Such local lifts can witness epimorphy without providing a sectionwise right inverse.

## Statements

- [Epimorphisms of condensed sets: statement](statement.md) (`CondensedSet.epi_iff_locallySurjective_on_compHaus`)

## In Mathlib

- [The functor from compact Hausdorff spaces to condensed sets preserves epimorphisms](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Condensed/EffectiveEpi.lean#L27 "instPreservesEpimorphismsCompHausCondensedSetCompHausToCondensed")
