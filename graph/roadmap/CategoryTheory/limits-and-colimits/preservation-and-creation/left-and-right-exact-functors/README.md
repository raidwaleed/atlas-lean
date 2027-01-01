# Left and right exact functors

For categories C and D, the category of left exact functors is the full subcategory of the functor category from C to D on the functors that preserve all finite limits. Morphisms are all natural transformations between those functors, with the usual identities and composition.

## Idea

Left exactness tests finite systems of compatibility conditions. Right exactness is the condition with all arrows reversed; neither condition requires choosing particular limits or colimits.

## Statements

- [The category of left exact functors](the-category-of-left-exact-functors.md) — `CategoryTheory.LeftExactFunctor`.
- [The category of right exact functors](the-category-of-right-exact-functors.md) — `CategoryTheory.RightExactFunctor`. The dual category serves the finite-colimit version of exactness, replacing preservation of finite limits by preservation of finite colimits.

## In Mathlib

- [Preservation for all finite indexing categories — `CategoryTheory.Limits.PreservesFiniteLimits`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Preserves/Finite.lean#L46 "CategoryTheory.Limits.PreservesFiniteLimits")
- [Preservation of the terminal object — `CategoryTheory.Limits.IsTerminal.isTerminalObj`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Terminal.lean#L48 "CategoryTheory.Limits.IsTerminal.isTerminalObj")
