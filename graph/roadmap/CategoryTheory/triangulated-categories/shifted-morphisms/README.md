# Shifted morphisms

Let $C$ be a category with shift functors $S_m$ indexed by an additive monoid $M$. For objects $X,Y$ of $C$ and $m\in M$, the type of degree-$m$ shifted morphisms from $X$ to $Y$ is $\operatorname{Hom}_C(X,S_m(Y))$.

## Idea

Degree is encoded in the target rather than in a new kind of arrow. A degree-zero shift is isomorphic to the identity, connecting this notation to ordinary hom sets.

## Statements

- [Morphisms into a shifted target](morphisms-into-a-shifted-target.md) — `CategoryTheory.ShiftedHom`.

## In Mathlib

- [Shifted morphisms and opposite categories](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/CategoryTheory/Shift/ShiftedHomOpposite.lean#L38 "CategoryTheory.ShiftedHom.opEquiv")
