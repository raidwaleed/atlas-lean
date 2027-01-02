# Closed and proper convex cones

Let $R$ be a partially ordered semiring with order-compatible addition and multiplication, and $E$ a topological space with the structure of an $R$-module. A proper cone in this convention is a closed submodule over the nonnegative scalars of $R$: it contains zero and is closed under addition and nonnegative scalar multiplication.

## Idea

The name does not impose the extra requirement that the cone contain no line. For example, the whole ambient space is a closed cone in this sense.

## Statements

- [Closed cones as nonnegative-scalar submodules](closed-cones-as-nonnegative-scalar-submodules.md) (`ProperCone`)

## In Mathlib

- [`PointedCone.closure`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Convex/Cone/Closure.lean#L63 "PointedCone.closure") — Taking the topological closure of a cone containing zero (`Mathlib/Analysis/Convex/Cone/Closure`).
