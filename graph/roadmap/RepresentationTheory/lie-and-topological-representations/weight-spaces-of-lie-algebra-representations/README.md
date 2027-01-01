# Weight spaces of Lie algebra representations

Let a Lie algebra $L$ over a commutative ring $R$ act on a module $M$, and let $\chi:L\to R$ be a function. Its weight space consists of the vectors $v$ such that $[x,v]=\chi(x)v$ for every $x\in L$, and is a Lie submodule of $M$.

## Idea

Fixing one operator only selects one eigenspace. A weight imposes one eigenvalue for each operator at once, so its space is their intersection and may be zero.

## Statements

- [Simultaneous eigenvectors for a weight](simultaneous-eigenvectors-for-a-weight.md) (`LieModule.weightSpace`)

## In Mathlib

- [Bundling a weight as a linear functional when the linear-weights hypothesis holds (`LieModule.Weight.toLinear`)](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Algebra/Lie/Weights/Linear.lean#L66 "LieModule.Weight.toLinear").
