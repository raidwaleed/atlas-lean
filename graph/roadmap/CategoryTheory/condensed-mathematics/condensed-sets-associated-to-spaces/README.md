# Condensed sets associated to spaces

For a topological space $X$ in universe $u+1$, its condensed set on compact Hausdorff test spaces in universe $u$ takes $S$ to the set of continuous maps $S\to X$. Restriction along a map of test spaces is precomposition.

## Idea

A section is a continuously varying family of points. Composition with a continuous map out of $X$ sends such families to families in the new target.

## Statements

- [Condensed sets associated to spaces: definition](statement.md) (`TopCat.toCondensedSet`)

## In Mathlib

- [From a compact Hausdorff space to its condensed set (`compHausToCondensed'`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Condensed/Functors.lean#L48 "compHausToCondensed'")
- [The adjunction between spaces and condensed sets (`topCatAdjunction`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Condensed/TopCatAdjunction.lean#L134 "CondensedSet.topCatAdjunction")
