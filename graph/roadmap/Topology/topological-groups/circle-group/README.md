# Circle group

The circle group consists of the complex numbers $z$ with $|z|=1$. Its operation is complex multiplication, its identity is $1$, and it carries the subspace topology from $\mathbb C$.

## Idea

Multiplying by a point of the circle rotates the circle. Writing a point as $e^{it}$ turns that multiplication into addition of angles modulo $2\pi$.

## Statements

- [Complex numbers of absolute value one (`Circle`)](complex-numbers-of-absolute-value-one.md)

## In Mathlib

- [The principal argument identifies the circle with the interval (−π, π\]](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L65 "Circle.argEquiv")
- [The additive circle is the quotient by the integer multiples of a period](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Instances/AddCircle/Defs.lean#L201 "AddCircle")
- [The additive circle of period one is the real line modulo the integers](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Instances/AddCircle/Real.lean#L50 "UnitAddCircle")
