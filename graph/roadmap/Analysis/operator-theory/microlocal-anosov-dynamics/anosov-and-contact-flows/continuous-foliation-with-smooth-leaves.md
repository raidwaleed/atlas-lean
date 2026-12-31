# Continuous foliation with smooth leaves

Let $M$ be a smooth manifold of dimension $n$ and let $0\le d\le n$. Write $B^k$ for the open unit ball of $\mathbb R^k$. A *continuous foliation of $M$ with smooth leaves of dimension $d$* is a partition of $M$ into sets, the *leaves*, with the following two properties.

1. Each leaf is given the structure of a connected smooth manifold of dimension $d$ with a countable base, for which the inclusion into $M$ is an injective immersion.
2. Every point of $M$ has an open neighborhood $U$ with a homeomorphism $\Psi:B^d\times B^{n-d}\to U$ such that for every $\nu\in B^{n-d}$ the map $\alpha\mapsto\Psi(\alpha,\nu)$ is a smooth embedding onto an open subset of a leaf, and such that all partial derivatives of $\Psi$ in the variable $\alpha$ are continuous on $B^d\times B^{n-d}$.

The sets $\Psi(B^d\times\{\nu\})$ are the *plaques* of $U$. The topology of a leaf can be finer than the one induced from $M$. The tangent spaces of the leaves form a continuous subbundle of $TM$ of rank $d$. Nothing is said about derivatives of $\Psi$ in the variable $\nu$: a foliation of this kind is smooth along each leaf, but it need not be smooth transversally to the leaves.

## Depends on

- [Immersions](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/immersions/immersion/immersion.md)

## Proof depends on

None.

## Expansion

The definition is complete; the remark on tangent spaces follows from the continuity of the first derivatives.

## Sources

- The definition is written out here, for the use of the word on the page on the [foliations of an Anosov flow](strong-and-weak-foliations-of-an-anosov-flow.md).
