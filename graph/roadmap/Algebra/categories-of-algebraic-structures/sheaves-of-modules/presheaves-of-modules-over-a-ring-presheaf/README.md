# Presheaves of modules over a ring presheaf

For a ring presheaf $R$ on a category $C$, a presheaf $M$ of $R$-modules assigns to each object $U$ a module $M(U)$ over the ring of sections $R(U)$. For $f:V\to U$ the restriction $M(U)\to M(V)$ is linear after restricting the scalars of $M(V)$ along $R(f)$. Restriction along an identity is the identity, and restriction along a composite is successive restriction.

## Idea

For example, a ring presheaf is a module over itself. Restricting a product of sections first restricts both factors and then multiplies them in the target ring of sections, $R(V)$.

## Statements

- [Presheaves of modules over a ring presheaf — definition](statement.md) (`PresheafOfModules`)

## In Mathlib

- [Use the construction for presheaves of commutative rings](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Category/ModuleCat/Presheaf/OfCommRing.lean#L28 "PresheafOfModulesOfCommRing")
