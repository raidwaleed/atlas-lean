# Abelian categories

An abelian structure on a category $C$ consists of a preadditive structure (abelian hom groups and biadditive composition), finite products, kernels and cokernels, with every monomorphism a kernel and every epimorphism a cokernel.

## Idea

For modules, an injection identifies its source with the kernel of the quotient map. The normality conditions require this behaviour and its dual for arbitrary abelian categories.

## Statements

- [Abelian categories: definition](statement.md) — `CategoryTheory.Abelian`.

## In Mathlib

- [A formulation of the abelian axioms without prescribed addition (`NonPreadditiveAbelian`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/NonPreadditive.lean#L76 "CategoryTheory.NonPreadditiveAbelian")
- [The opposite of an abelian category is abelian](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/Opposite.lean#L28 "CategoryTheory.instAbelianOpposite")
- [Transporting an abelian structure through an equivalence (`abelianOfEquivalence`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/Transfer.lean#L110 "CategoryTheory.abelianOfEquivalence")
- [The abelian structure on a functor category with abelian target (`functorCategoryAbelian`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/FunctorCategory.lean#L93 "CategoryTheory.Abelian.functorCategoryAbelian")
- [Abelianness of a full subcategory containing zero and closed under kernels, cokernels and finite products](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Abelian/Subcategory.lean#L63 "CategoryTheory.ObjectProperty.instAbelianFullSubcategoryOfContainsZeroOfIsClosedUnderKernelsOfIsClosedUnderCokernelsOfIsClosedUnderFiniteProducts")
