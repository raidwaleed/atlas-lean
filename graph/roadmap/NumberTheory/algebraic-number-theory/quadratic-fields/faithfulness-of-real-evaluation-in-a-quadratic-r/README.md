# Faithfulness of real evaluation in a quadratic ring

Let $d\ge0$ be an integer that is not the square of any integer. Form the ring of formal pairs $a+bT$ with $a,b\in\mathbb Z$ and $T^2=d$, and evaluate $T$ at the nonnegative real square root of $d$. The resulting ring homomorphism $a+bT\mapsto a+b\sqrt d$ is injective.

## Idea

If the irrational coefficient $\sqrt d$ could cancel a nonzero difference of rational coefficients, it would itself be a rational number. The nonsquare hypothesis prevents that collapse.

## Statements

- [Injectivity for a nonnegative nonsquare radicand](injectivity-for-a-nonnegative-nonsquare-radicand.md) — `Zsqrtd.toReal_injective`.
- [Ring maps from a quadratic ring](ring-maps-from-a-quadratic-ring.md) — evaluation at a chosen square root in a commutative ring.

## In Mathlib

- [`Zsqrtd`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Zsqrtd/Basic.lean#L30 "Zsqrtd") — formal pairs for the quadratic ring.
