# Abelian groups form an abelian category

Fix a universe $u$. Abelian groups with carriers in $u$ and additive homomorphisms form an abelian category: homomorphisms between each fixed pair of groups form an abelian group under pointwise addition, and composition is additive in each variable. Finite biproducts, kernels and cokernels exist, every monomorphism is a kernel, and every epimorphism is a cokernel.

## Idea

For a subgroup inclusion, the quotient map has exactly that subgroup as kernel. Dually, a surjective homomorphism identifies its target with the quotient by its kernel.

## Statements

- [Abelian groups form an abelian category](statement.md) — `AddCommGrpCat.instAbelian`.

## In Mathlib

- [Pointwise addition of homomorphisms supplies the preadditive structure](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Category/Grp/Preadditive.lean#L66 "AddCommGrpCat.instPreadditive")
