# Continuous linear left inverses

Let $R$ be a semiring and let $E,F$ be additive commutative monoids with $R$-module structures and topologies. A continuous $R$-linear map $f:E\to F$ admits a continuous linear left inverse when some continuous $R$-linear $g:F\to E$ satisfies $g(f(x))=x$ for every $x\in E$. No continuity of addition or scalar multiplication is an extra hypothesis.

## Idea

The identity is required on the domain of $f$, not throughout the target. This is the distinction between recovering inputs and having a two-sided inverse.

## Statements

- [Undoing a continuous linear map on its domain](undoing-a-continuous-linear-map-on-its-domain.md) (`ContinuousLinearMap.HasLeftInverse`)

## In Mathlib

- [Product coordinates from surjective maps with complementary kernels](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Normed/Module/Complemented.lean#L67 "ContinuousLinearMap.coe_equivProdOfSurjectiveOfIsCompl") (`Analysis/Normed/Module/Complemented`)
