# Algebras and lattices of continuous functions

Let $R$ be a commutative semiring, $A$ a semiring with a topology in which addition and multiplication are continuous, made into an $R$-algebra, and $\alpha$ a topological space. The continuous functions from $\alpha$ to $A$ form an $R$-subalgebra of the algebra of all functions $\alpha\to A$ with pointwise operations.

## Idea

Sums, products and scalar multiples of continuous functions are continuous, and constants are continuous. The same pointwise recipe gives orders, lattice operations and star operations on continuous functions.

## Statements

- [Continuous functions as a subalgebra of all functions (`continuousSubalgebra`)](continuous-functions-as-a-subalgebra-of-all-func.md)

## In Mathlib

- [The absolute value of a continuous function into a lattice-ordered group is taken pointwise](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/ContinuousMap/Lattice.lean#L45 "ContinuousMap.mabs_apply")
- [Continuous maps into a locally convex space form a locally convex space](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/ContinuousMap/LocallyConvex.lean#L25 "ContinuousMap.instLocallyConvexSpace")
- [Continuous maps into a partial order are ordered pointwise](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/ContinuousMap/Ordered.lean#L32 "ContinuousMap.le_def")
- [The star of a continuous map into a star-structured space is taken pointwise](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Topology/ContinuousMap/Star.lean#L51 "ContinuousMap.star_apply")
