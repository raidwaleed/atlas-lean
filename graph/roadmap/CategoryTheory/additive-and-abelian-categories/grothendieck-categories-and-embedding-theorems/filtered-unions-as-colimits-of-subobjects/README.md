# Filtered unions as colimits of subobjects

Let $C$ be Grothendieck abelian relative to a universe $w$, and let $J$ be a $w$-small filtered category. Fix an object $X$ of $C$ and a $J$-diagram of monomorphisms $A_j\to X$ with transition maps over $X$. Let $A$ be the vertex of any colimit cocone on the domains, and suppose $f:A\to X$ composes with each cocone leg to give the chosen monomorphism. Then $f$ represents the supremum of the subobjects represented by the $A_j\to X$.

## Idea

A subobject is an upper bound if every stage factors into it over $X$. The colimit property assembles these compatible factorizations, giving the least upper bound rather than just some containing subobject.

## Statements

- [Filtered unions as colimits of subobjects: statement](statement.md) — `CategoryTheory.IsGrothendieckAbelian.subobjectMk_of_isColimit_eq_iSup`.

## In Mathlib

- [Mapping into colimits of monomorphisms over a sufficiently filtered index category (`preservesColimit_coyoneda_obj_of_mono`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/GrothendieckCategory/ColimCoyoneda.lean#L228 "CategoryTheory.IsGrothendieckAbelian.preservesColimit_coyoneda_obj_of_mono")
- [Monomorphisms are closed under transfinite composition in a Grothendieck abelian category](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/GrothendieckCategory/Monomorphisms.lean#L33 "CategoryTheory.IsGrothendieckAbelian.instIsStableUnderTransfiniteCompositionMonomorphisms")
