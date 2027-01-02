# A closed convex set is strictly convex exactly when its boundary contains no segment

Let $C\subseteq\mathbb R^3$ be a closed [convex set](../../convex-set.md) with nonempty interior. Then the following are equivalent:

1. $C$ is strictly convex: for distinct $x,y\in C$, every point of the open segment between $x$ and $y$ lies in the interior of $C$;
2. the boundary $\partial C$ contains no nontrivial line segment.

Compactness is not assumed, so $C$ need not be a [strictly convex body](../ulam-s-floating-body-problem/is-strictly-convex-body.md); for $C=\mathbb R^3$ both conditions hold.

## Depends on

- [Convex set](../../convex-set.md)

## Proof depends on

- [A closed convex set has a supporting plane at each boundary point](../../convex-geodesic-bending/supporting-plane-at-a-boundary-point.md), for a supporting plane at a non-interior point of an open segment

## Expansion

The proof, by a supporting plane at a boundary point of an open segment, is in the pull-request description.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §12B, p. 106 (not read; unverified), where the equivalence is stated without proof.
- The argument is derived here.
