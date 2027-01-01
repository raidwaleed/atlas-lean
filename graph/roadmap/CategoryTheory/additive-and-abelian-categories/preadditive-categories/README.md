# Preadditive categories

A preadditive structure on a category $C$ gives each hom set an abelian group law. Composing on either side by a fixed arrow distributes over addition of parallel arrows. No product or zero object is part of these data.

## Idea

For modules, maps are added pointwise. For example, restricting two maps along the same linear map before adding gives the same answer as restricting their sum.

## Statements

- [Preadditive categories: definition](statement.md) — `CategoryTheory.Preadditive`.

## In Mathlib

- [The comma category of additive functors between preadditive categories is preadditive](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/Comma.lean#L83 "CategoryTheory.instPreadditiveComma")
- [Adding natural transformations pointwise (`functorCategoryPreadditive`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/FunctorCategory.lean#L39 "CategoryTheory.functorCategoryPreadditive")
- [The preadditive structure on the ind-category](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/Indization.lean#L31 "CategoryTheory.instPreadditiveInd")
- [The induced addition on hom groups in the opposite category](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/Opposite.lean#L27 "CategoryTheory.instPreadditiveOpposite")
- [Preadditivity of the one-object category of a ring](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/SingleObj.lean#L24 "CategoryTheory.instPreadditiveSingleObj")
- [Transporting addition along a fully faithful functor (`ofFullyFaithful`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/Transfer.lean#L36 "CategoryTheory.Preadditive.ofFullyFaithful")
- [Preadditivity of algebras for an additive monad (`algebraPreadditive`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/EilenbergMoore.lean#L34 "CategoryTheory.Monad.algebraPreadditive")
- [Preadditivity of algebras for an additive endofunctor (`algebraPreadditive`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Preadditive/EndoFunctor.lean#L35 "CategoryTheory.Endofunctor.algebraPreadditive")
