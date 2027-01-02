# Dual cones and Farkas' lemma

Let $R$ be a partially ordered commutative ring with order-compatible operations and a topology in which each upper ray is closed. Let $M,N$ be $R$-modules equipped with topologies. Suppose $p:M\times N\to R$ is a jointly continuous bilinear pairing for which $x\mapsto p(x,-)$ is a bijection from $M$ to the continuous $R$-linear functionals on $N$, and $y\mapsto p(-,y)$ is a bijection from $N$ to the continuous $R$-linear functionals on $M$. The dual cone of $S\subseteq M$ is the closed cone of $y\in N$ satisfying $p(x,y)\ge0$ for every $x\in S$.

## Idea

Each point of the original set imposes one inequality. A point outside a closed cone can sometimes be detected by a single functional violating such an inequality; this is the separation viewpoint behind alternatives of Farkas type.

## Statements

- [The cone defined by a pairing](the-cone-defined-by-a-pairing.md) (`ProperCone.dual`)

## In Mathlib

- [`ProperCone.innerDual`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Convex/Cone/InnerDual.lean#L59 "ProperCone.innerDual") — Duality for the inner-product pairing (`Mathlib/Analysis/Convex/Cone/InnerDual`).
- [`ProperCone.hyperplane_separation_point`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Convex/Cone/Dual.lean#L133 "ProperCone.hyperplane_separation_point") — Separating a point outside the cone by a continuous linear functional (`Mathlib/Analysis/Convex/Cone/Dual`).
