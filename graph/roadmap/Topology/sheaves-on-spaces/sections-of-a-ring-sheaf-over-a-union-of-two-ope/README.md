# Sections of a ring sheaf over a union of two opens

Let $F$ be a sheaf of commutative rings on a topological space $X$ and let $U,V$ be open subsets. The ring $F(U\cup V)$ is identified, by a ring isomorphism, with the subring of $F(U)\times F(V)$ consisting of the pairs $(s,t)$ whose restrictions to $U\cap V$ agree.

## Idea

This is the sheaf condition for a cover by two open sets, written inside the category of rings: a section over the union is the same as two sections that match on the overlap.

## Statements

- [The ring of sections over a union of two opens (`TopCat.Sheaf.objSupIsoProdEqLocus`)](the-ring-of-sections-over-a-union-of-two-opens.md)

## In Mathlib

- [The presheaf of total quotient rings, obtained by inverting the sections that are non-zero-divisors at every stalk](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Sheaves/CommRingCat.lean#L138 "TopCat.Presheaf.totalQuotientPresheaf")
