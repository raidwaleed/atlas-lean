# Topological monoids

On a topological space $M$ equipped with a multiplication, joint continuity means that $(x,y)\mapsto xy$ is continuous from the product space $M\times M$ to $M$. A monoid carrying such a topology is a topological monoid; the definition of joint continuity itself does not require associativity or an identity.

## Idea

Separate continuity tests one factor at a time. Joint continuity allows both factors to vary, for instance when forming the square of a varying element.

## Statements

- [Joint continuity of multiplication (`ContinuousMul`)](joint-continuity-of-multiplication.md)

## In Mathlib

- [Every fixed natural power defines a continuous self-map of a topological monoid](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/Monoid.lean#L811 "continuous_pow")
