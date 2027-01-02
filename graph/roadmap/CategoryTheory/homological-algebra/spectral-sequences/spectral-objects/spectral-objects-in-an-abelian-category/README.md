# Spectral objects in an abelian category

For an index category $I$ and an abelian category $C$, a spectral object gives, in each integer degree $n$, a functor $H^n$ from arrows of $I$ and their commutative squares to $C$. For composable $f,g$ it has a natural connecting map from $H^n(g)$ to $H^{n+1}(f)$. With the canonical maps induced by the squares from $f$ to $gf$ and from $gf$ to $g$, these maps make an exact sequence through $H^n(f),H^n(gf),H^n(g),H^{n+1}(f)$ continuing in both directions.

## Idea

For a filtration, think of the value on an interval as the cohomology of a successive quotient. Cutting a longer interval into two pieces produces exactly the three terms linked by the connecting map.

## Statements

- [Spectral objects in an abelian category: definition](statement.md) (`CategoryTheory.Abelian.SpectralObject`)

## In Mathlib

- [Take the kernel of the connecting map to obtain cycles (`CategoryTheory.Abelian.SpectralObject.cycles`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Homology/SpectralObject/Cycles.lean#L61 "CategoryTheory.Abelian.SpectralObject.cycles")
