# Derivative of a bounded bilinear map

Let $E,F,G$ be normed spaces over a nontrivially normed field. At every $(x,y)$, a bounded bilinear map $b:E×F→G$ has Fréchet derivative $(u,v)↦b(u,y)+b(x,v)$.

## Idea

Varying both arguments produces three terms in the increment. Two are linear in the displacement; the remaining term uses both displacements and is of smaller order.

## Statements

- [Linear approximation of a bounded bilinear map](linear-approximation-of-a-bounded-bilinear-map.md) (`IsBoundedBilinearMap.hasFDerivAt`)

## In Mathlib

- [Differentiating composition of two varying continuous linear maps](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/FDeriv/CompCLM.lean#L49 "HasStrictFDerivAt.clm_comp") (`FDeriv/CompCLM`)
- [Varying the linear map substituted into an alternating map](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/FDeriv/ContinuousAlternatingMap.lean#L67 "ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap") (`FDeriv/ContinuousAlternatingMap`)
- [Varying the linear map substituted into a multilinear map](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Calculus/FDeriv/ContinuousMultilinearMap.lean#L63 "ContinuousMultilinearMap.hasStrictFDerivAt_compContinuousLinearMap") (`FDeriv/ContinuousMultilinearMap`)
