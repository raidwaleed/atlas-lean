# Free Yoneda sheaves

Let (C,J) be a site with morphisms in universe v and let A admit coproducts indexed by v-small types and weak sheafification of A-valued presheaves. For X in C and M in A, the free Yoneda sheaf is the sheafification of the presheaf assigning to Y one coproduct summand M per arrow Y → X, with restriction reindexing by precomposition.

## Idea

The copy of M indexed by the identity of X acts as a generator. Its images along arrows into X determine what happens to every other summand.

## Statements

- [Free Yoneda sheaves](statement.md) — `CategoryTheory.Sheaf.freeYoneda`.

## In Mathlib

- [The free Yoneda presheaf before sheafification — `CategoryTheory.Presheaf.freeYoneda`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Generator/Presheaf.lean#L37 "CategoryTheory.Presheaf.freeYoneda")
