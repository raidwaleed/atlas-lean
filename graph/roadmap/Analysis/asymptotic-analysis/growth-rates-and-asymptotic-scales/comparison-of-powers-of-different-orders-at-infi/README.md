# Comparison of powers of different orders at infinity

In a linearly and strictly ordered normed field with its order topology, let $p<q$ be natural numbers. As $x$ tends to $+∞$, $x^p=o(x^q)$. This means that for every real $ε>0$ there is a threshold beyond which $‖x^p‖≤ε‖x^q‖$.

## Idea

For positive $x$, dividing the two powers leaves the reciprocal of a positive power. The difference in degrees is what makes the relative size vanish.

## Statements

- [Lower powers are little o of higher powers](lower-powers-are-little-o-of-higher-powers.md) (`Asymptotics.isLittleO_pow_pow_atTop_of_lt`)

## In Mathlib

- [`tendsto_rpow_neg_atTop`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L49 "tendsto_rpow_neg_atTop") — negative real powers approach zero at positive infinity (`Analysis/SpecialFunctions/Pow/Asymptotics`).
