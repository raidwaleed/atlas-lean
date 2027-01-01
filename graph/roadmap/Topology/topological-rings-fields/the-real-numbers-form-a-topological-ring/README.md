# The real numbers form a topological ring

With its usual topology and ring structure, $\mathbb R$ is a topological ring. Addition and multiplication are jointly continuous maps $\mathbb R^2\to\mathbb R$ for the product topology, and negation is continuous on $\mathbb R$.

## Idea

Controlling a product requires controlling both inputs near the chosen pair. Unlike addition, multiplication need not have a single tolerance that works everywhere on the plane.

## Statements

- [Continuity of the real ring operations (`instIsTopologicalRingReal`)](continuity-of-the-real-ring-operations.md)

## In Mathlib

- [Uniform continuity of real addition](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/Ring/Real.lean#L43 "Real.uniformContinuous_add")
- [Uniform continuity of real negation](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/Algebra/Ring/Real.lean#L50 "Real.uniformContinuous_neg")
