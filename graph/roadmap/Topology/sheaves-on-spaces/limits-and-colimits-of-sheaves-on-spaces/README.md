# Limits and colimits of sheaves on spaces

Let $\mathcal C$ be a category with limits of shape $J$ and $X$ a topological space. If $F$ is a $J$-shaped diagram of $\mathcal C$-valued presheaves on $X$ each of which is a sheaf, then the apex of every limit cone of $F$ in presheaves is again a sheaf.

## Idea

Limits of presheaves are computed open set by open set, and limits commute with the limits expressing the sheaf condition. So sheaves are closed under limits taken among presheaves.

## Statements

- [A limit of sheaves computed in presheaves is a sheaf (`TopCat.isSheaf_of_isLimit`)](a-limit-of-sheaves-computed-in-presheaves-is-a-s.md)

## In Mathlib

- [The chosen limit of a diagram of sheaves, taken among presheaves, is a sheaf](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Sheaves/Limits.lean#L63 "TopCat.limit_isSheaf")
