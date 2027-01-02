# A closed region that is locally strictly convex at its boundary is strictly convex

Let $R\subseteq\mathbb R^3$ be a closed set whose interior $U$ is nonempty and connected and which is the closure of $U$. Suppose every boundary point $p$ of $R$ has an open convex neighbourhood $W$ such that $R\cap W$ is convex and $\partial R\cap W$ contains no nontrivial line segment. Then $R$ is strictly convex: for distinct $x,y\in R$, every point of the open segment between them lies in $U$. In particular $R$ and $U$ are convex.

The local condition is imposed only at boundary points; near an interior point a small ball inside $R$ serves.

## Depends on

- [Convex set](../../convex-set.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- A connected open subset of $\mathbb R^3$ is connected by polygonal paths, for joining two interior points
- [A closed convex set has a supporting plane at each boundary point](../../convex-geodesic-bending/supporting-plane-at-a-boundary-point.md), for excluding a first contact of a swept segment with the boundary
- [A closed convex set is strictly convex exactly when its boundary contains no segment](strict-convexity-and-boundary-segments.md), for strict convexity once convexity is known

## Expansion

The proof, by sweeping a segment along a polygonal path in the interior, is in the pull-request description.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §12C, proof of Theorem 12.11, pp. 107–108 (not read; unverified).
- The argument is derived here.
