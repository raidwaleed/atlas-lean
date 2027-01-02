# The Freyd–Mitchell embedding theorem

For an abelian category $C$ whose object and morphism universes are $u$ and $v$, let $w=\max(u,v)$. There exist a ring $R$ with carrier in universe $w$ and a full and faithful functor from $C$ to left $R$-modules with underlying types in $w$ that preserves finite limits and finite colimits.

## Idea

Fullness says that an arbitrary linear map between two objects of the image already comes from the category. This is stronger than merely representing the objects and retaining distinct arrows.

## Statements

- [The Freyd–Mitchell embedding theorem: statement](statement.md) — `CategoryTheory.Abelian.freyd_mitchell`.

## In Mathlib

- [The auxiliary module embedding from the opposite of a Grothendieck abelian category (`embedding`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/GrothendieckCategory/ModuleEmbedding/Opposite.lean#L85 "CategoryTheory.Abelian.IsGrothendieckAbelian.OppositeModuleEmbedding.embedding")
