# Light condensed objects

For a category $C$, light condensed objects in $C$ are $C$-valued sheaves for the coherent topology on light profinite test spaces in a fixed universe. These are second-countable profinite spaces; finite jointly surjective families generate their coherent topology. Arrows are natural transformations of the underlying presheaves, with pointwise identities and composition.

## Idea

The difference from ordinary condensed objects is the choice of test site. An essentially small site allows its set-valued sheaves to use the same universe as its test spaces.

## Statements

- [Light condensed objects: definition](statement.md) (`LightCondensed`)

## In Mathlib

- [A light condensed object from a sheaf on light profinite sets (`ofSheafLightProfinite`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Condensed/Light/Explicit.lean#L47 "LightCondensed.ofSheafLightProfinite")
- [Sheafification on light profinite sets (`hasSheafify`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Condensed/Light/Instances.lean#L38 "LightProfinite.hasSheafify")
- [A small-site model of light condensed objects (`equivSmall`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Condensed/Light/Small.lean#L32 "LightCondensed.equivSmall")
