# Source-local closure of a morphism property

Let $K$ be a precoverage on a category, specifying covering families of arrows into its objects, and let $P$ be a property of arrows. Its source-local closure is the least arrow class $Q$ containing $P$, invariant under isomorphisms of arrows, with this rule: for every arrow $f:X\to Y$ and every $K$-covering presieve on $X$, one has $Q(f)$ if and only if $Q(f\circ u)$ for every arrow $u$ in that presieve. A presieve is a family of arrows with common target, not required to be closed under precomposition.

## Idea

Starting with local models such as open immersions, this construction allows maps assembled from those models on a source cover. It does not require one model to describe the entire source at once.

## Statements

- [Source-local closure of a morphism property: definition](statement.md) (`CategoryTheory.MorphismProperty.sourceLocalClosure`)

## In Mathlib

- [Local properties of morphisms and local closure (`IsLocalAtSource`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/MorphismProperty/Local.lean#L158 "CategoryTheory.MorphismProperty.IsLocalAtSource")
