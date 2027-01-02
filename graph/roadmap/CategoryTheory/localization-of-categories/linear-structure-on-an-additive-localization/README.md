# Linear structure on an additive localization

Let $R$ be a ring, let $C,D$ be preadditive categories, and suppose $C$ is $R$-linear. Given an additive functor $L:C\to D$ that localizes $C$ at a class $W$ of arrows, there is an $R$-linear structure on $D$ obtained from the action of $R$ on the centre of $C$ (the ring of natural endomorphisms of its identity functor).

## Idea

Multiplication by a scalar commutes with every source arrow. It therefore commutes with the formal inverse of a denominator as well, which is the key to making the scalar action consistent on fractions.

## Statements

- [Linear structure on an additive localization](statement.md) (`CategoryTheory.Localization.linear`).

## In Mathlib

- [Passing a central endomorphism to the localization (`localization`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Center/Localization.lean#L38 "CategoryTheory.CatCenter.localization")
- [Lifting sums of natural transformations (`liftNatTrans_add`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Localization/Preadditive.lean#L38 "CategoryTheory.Localization.liftNatTrans_add")
