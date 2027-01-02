# Normal idempotents are star projections

Let $A$ be a possibly nonunital ring with a proper involution $a\mapsto a^{\ast}$: $a^{\ast}a=0$ only for $a=0$. Every C*-algebra is an example. An element $p$ is a star projection if and only if $pp=p$ and $p$ commutes with its adjoint $p^{\ast}$. A star projection is a self-adjoint idempotent.

## Idea

Idempotence alone need not give an orthogonal projection. When the involution is proper, the added commutation with the adjoint suffices for self-adjointness.

## Statements

- [Normality characterises the self-adjoint idempotents](normality-characterises-the-self-adjoint-idempot.md) (`isStarProjection_iff_isIdempotentElem_and_isStarNormal`)

## In Mathlib

- [Recognising idempotents through their quasispectrum](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Projection.lean#L26 "isIdempotentElem_iff_quasispectrum_subset") (`Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Projection`)
