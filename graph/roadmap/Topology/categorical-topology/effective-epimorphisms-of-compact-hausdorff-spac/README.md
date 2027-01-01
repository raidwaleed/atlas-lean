# Effective epimorphisms of compact Hausdorff spaces

For a continuous map $\pi:X\to B$ between compact Hausdorff spaces, the following are equivalent: $\pi$ is an effective epimorphism in the category of compact Hausdorff spaces; $\pi$ is an epimorphism there; $\pi$ is surjective.

## Idea

A continuous surjection between compact Hausdorff spaces is a quotient map, so $B$ is recovered from $X$ by identifying points with the same image. This makes these categories precoherent.

## Statements

- [Effective epimorphisms of compact Hausdorff spaces are the surjections (`CompHaus.effectiveEpi_tfae`)](effective-epimorphisms-of-compact-hausdorff-spac.md)

## In Mathlib

- [A continuous surjection between compact Hausdorff spaces with a property is an effective epimorphism](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/CompHausLike/EffectiveEpi.lean#L39 "CompHausLike.effectiveEpiStruct")
- [A map of light profinite spaces is an effective epimorphism exactly when it is surjective](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/LightProfinite/EffectiveEpi.lean#L31 "LightProfinite.effectiveEpi_iff_surjective")
- [The same equivalence for maps of profinite spaces](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/Profinite/EffectiveEpi.lean#L38 "Profinite.effectiveEpi_tfae")
- [The same equivalence for maps of Stonean spaces](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/Stonean/EffectiveEpi.lean#L37 "Stonean.effectiveEpi_tfae")
