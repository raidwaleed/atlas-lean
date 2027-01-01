# Extended logarithm as an order isomorphism

The extended logarithm is an order isomorphism from the extended nonnegative reals $[0,+\infty]$ onto the extended reals $[-\infty,+\infty]$, with the extended exponential as inverse. On positive finite inputs it agrees with the ordinary real logarithm; it sends $0$ to $-\infty$ and $+\infty$ to $+\infty$.

## Idea

The two endpoints are forced by order: extending the graph while keeping a bijection must send the smallest input to the smallest output and the largest to the largest.

## Statements

- [An order-preserving bijection including the endpoints](an-order-preserving-bijection-including-the-endp.md) (`ENNReal.logOrderIso`)

## In Mathlib

- [Extending the logarithm from finite positive values to both endpoints](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/SpecialFunctions/Log/ENNRealLog.lean#L51 "ENNReal.log") (`Mathlib/Analysis/SpecialFunctions/Log/ENNRealLog`, `ENNReal.log`)
- [Extending the inverse exponential to both infinite arguments](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/SpecialFunctions/Log/ERealExp.lean#L45 "EReal.exp") (`Mathlib/Analysis/SpecialFunctions/Log/ERealExp`, `EReal.exp`)
