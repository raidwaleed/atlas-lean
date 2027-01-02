# Category of topological spaces

An object of the category of topological spaces is a type together with a topology on it; morphisms are continuous maps, composed as functions.

## Idea

Many topological constructions are universal properties in this category: discrete and indiscrete topologies are adjoints of the forgetful functor, and the effective epimorphisms of the category are the quotient maps.

## Statements

- [Bundled topological spaces (`TopCat`)](bundled-topological-spaces.md)
- [Epimorphisms of spaces are the surjections (`TopCat.epi_iff_surjective`)](epimorphisms-of-spaces-are-the-surjections.md): Serves the main definition: it identifies the epimorphisms of the category.

## In Mathlib

- [The discrete topology functor is left adjoint to the forgetful functor to sets](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/TopCat/Adjunctions.lean#L35 "TopCat.adj₁")
- [The effective epimorphisms of topological spaces are the quotient maps](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/TopCat/EffectiveEpi.lean#L61 "TopCat.effectiveEpi_iff_isQuotientMap")
- [Lifting a space to a larger universe, up to homeomorphism](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/TopCat/ULift.lean#L36 "TopCat.uliftFunctor")
- [Continuous maps into a fixed space as a presheaf on the category of spaces](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/TopCat/Yoneda.lean#L49 "ContinuousMap.yonedaPresheaf'")
