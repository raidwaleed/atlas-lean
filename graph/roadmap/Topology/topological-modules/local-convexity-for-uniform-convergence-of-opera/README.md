# Local convexity for uniform convergence of operators

Let $E,F$ be vector spaces over normed fields $k,l$ respectively, and fix a ring homomorphism $\sigma:k\to l$. Suppose $E$ is equipped with a topology and $F$ is an additive topological group. Let a partially ordered semiring $R$ act on $F$ as a module, commuting with the $l$-action, with each fixed $R$-scalar acting continuously. If $F$ is locally convex over $R$, the continuous $\sigma$-semilinear maps $E\to F$ are locally convex over $R$ for uniform convergence on any nonempty family of subsets of $E$ directed by inclusion. Local convexity means each neighbourhood of a point contains a convex neighbourhood of that point.

## Idea

A condition requiring the values on a chosen test set to lie in a convex neighbourhood of zero is convex in the map: convex combinations are evaluated point by point in the target.

## Statements

- [Local convexity for uniform convergence on a family of sets (`UniformConvergenceCLM.locallyConvexSpace`)](local-convexity-for-uniform-convergence-on-a-fam.md)

## In Mathlib

- [The evaluation-seminorm description of pointwise convergence for normed targets](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/LocallyConvex/PointwiseConvergence.lean#L70 "PointwiseConvergenceCLM.withSeminorms")
