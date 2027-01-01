# Light profinite spaces

The category of light profinite spaces is the category of compact Hausdorff spaces that are totally disconnected and second countable, with continuous maps as morphisms.

## Idea

Light profinite spaces are the limits of sequences of finite discrete spaces, indexed by the natural numbers. They are the test spaces of light condensed mathematics.

## Statements

- [Light profinite spaces (`LightProfinite`)](light-profinite-spaces.md)

## In Mathlib

- [A light profinite space as a cone, with the space itself as apex, over its sequence of finite quotients](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/LightProfinite/AsLimit.lean#L67 "LightProfinite.asLimitCone")
- [Finite products give light profinite spaces a cartesian monoidal structure](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/LightProfinite/Cartesian.lean#L29 "LightProfinite.instCartesianMonoidalCategory")
- [For a limit cone over a sequence of finite sets, viewed as light profinite spaces, whose projections are surjective, the comparison functor from the index category is initial](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/LightProfinite/Extend.lean#L79 "LightProfinite.Extend.functor_initial")
- [The one-point space is terminal among light profinite spaces](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/LightProfinite/Limits.lean#L43 "LightProfinite.isTerminalPUnit")
- [The one-point compactification of the natural numbers as a light profinite space](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/LightProfinite/Sequence.lean#L56 "LightProfinite.NatUnionInfty")
- [Every nonempty light profinite space is an injective object among profinite spaces](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Category/LightProfinite/Injective.lean#L143 "Profinite.injective_of_light")
