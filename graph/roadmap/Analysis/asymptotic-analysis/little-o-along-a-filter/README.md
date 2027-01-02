# Little o along a filter

Let $f,g$ be functions on a common domain with normed values, and let $L$ be a filter on that domain. Writing $f=o_L(g)$ means that for every real $ε>0$, the inequality $‖f(x)‖≤ε‖g(x)‖$ holds eventually along $L$.

## Idea

How far one must go along the filter may depend on the requested scale. Unlike a quotient test, the inequality still has meaning at zeros of the comparison function.

## Statements

- [Eventual bounds at every positive scale](eventual-bounds-at-every-positive-scale.md) (`Asymptotics.IsLittleO`)

## In Mathlib

- [`Asymptotics.IsLittleO.isBigO`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Asymptotics/Basic.lean#L70 "Asymptotics.IsLittleO.isBigO") — a little-o estimate gives a big-O estimate (`Analysis/Asymptotics/Basic`).
- [`Asymptotics.isLittleO_principal`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Asymptotics/Lemmas.lean#L53 "Asymptotics.isLittleO_principal") — the little-o condition on a principal filter (`Analysis/Asymptotics/Lemmas`).
