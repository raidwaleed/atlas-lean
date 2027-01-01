# Big O along a filter

For functions $f,g$ on the same domain with normed values and a filter $L$ there, $f=O_L(g)$ means that some real $C$ satisfies $‖f(x)‖≤C‖g(x)‖$ eventually along $L$.

## Idea

The filter tells which inputs may be ignored; the single constant must work on all the remaining inputs.

## Statements

- [Eventual domination by one constant](eventual-domination-by-one-constant.md) (`Asymptotics.IsBigO`)

## In Mathlib

- [`Asymptotics.isBigO_completion_right`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Asymptotics/Completion.lean#L37 "Asymptotics.isBigO_completion_right") — embedding the comparison function into its completion does not affect the bound (`Analysis/Asymptotics/Completion`).
- [`Asymptotics.isBigO_fst_prod`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Asymptotics/Prod.lean#L45 "Asymptotics.isBigO_fst_prod") — a coordinate is bounded by the product-valued function (`Analysis/Asymptotics/Prod`).
