# Inversion on the positive elements of an ordered field

Let $K$ be a linearly ordered field, with its order compatible with addition and multiplication. On the set $K_{>0}=\{x\in K:0<x\}$ the inverse operation sends $x$ to its field inverse $x^{-1}$, regarded as a positive element. Zero is not a member of this set.

## Idea

In $\mathbb Q$, the inverse of the positive fraction $2/3$ is again a positive fraction, $3/2$. The positivity proof is what lets inversion stay inside the new carrier without adding a separate case for zero.

Source: Mathlib, [`Positive.Subtype.inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Positive/Field.lean#L28 "Positive.Subtype.inv").

## Statements

- [Inversion on the positive elements of an ordered field](statement.md)

## In Mathlib

- [`Positive.coe_zpow`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Order/Positive/Field.lean#L37 "Positive.coe_zpow") — compatibility with integer powers.
