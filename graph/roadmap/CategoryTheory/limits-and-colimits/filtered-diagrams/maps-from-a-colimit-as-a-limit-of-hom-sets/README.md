# Maps from a colimit as a limit of hom sets

Let $C$ have morphisms in universe $v$. Suppose $F:I\to C$ has a colimit and the category of $v$-small types has limits of shape $I^{\mathrm{op}}$. For each $A\in C$ there is an isomorphism from $\operatorname{Hom}_C(\operatorname{colim} F,A)$ to the limit over $I^{\mathrm{op}}$ of $i\mapsto\operatorname{Hom}_C(F(i),A)$, whose transition maps act by precomposition.

## Idea

Precomposing a map with all the colimit injections gives a compatible family of maps. The universal property recovers the original map uniquely from that family.

## Statements

- [The hom-set comparison for a colimit](the-hom-set-comparison-for-a-colimit.md) — `CategoryTheory.Limits.colimitHomIsoLimitYoneda`.

## In Mathlib

- [Representing a map of direct limits after reindexing — `CategoryTheory.Limits.exists_eq_isColimitMap_of_preservesColimit_coyoneda`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Limits/ConstructLimitMap.lean#L103 "CategoryTheory.Limits.exists_eq_isColimitMap_of_preservesColimit_coyoneda")
