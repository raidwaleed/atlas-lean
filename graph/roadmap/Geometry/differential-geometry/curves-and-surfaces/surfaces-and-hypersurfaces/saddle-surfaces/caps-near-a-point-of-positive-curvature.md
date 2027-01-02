# A surface has small caps near an interior point of positive Gaussian curvature

Let $\Sigma\subset\mathbb R^3$ be a smooth embedded surface and let $p$ be an interior point of $\Sigma$ with Gaussian curvature $K(p)>0$. Then every neighbourhood of $p$ in $\mathbb R^3$ contains a [cap](cap-of-a-surface.md) of $\Sigma$ whose boundary curve lies in an affine plane parallel to the tangent plane $T_p\Sigma$ and whose interior contains $p$.

Concretely, write $\Sigma$ near $p$ as $\{p+x+f(x)\nu:x\in V\}$ over an open set $V$ of the tangent plane, for the unit normal $\nu$ at $p$ that makes both principal curvatures positive. If $f$ is strictly convex on a closed disc $U\subseteq V$ about $0$ and $0<\varepsilon<\min_{\partial U}f$, then $\{p+x+f(x)\nu:x\in U,\ f(x)\le\varepsilon\}$ is a cap with boundary in the plane $p+\varepsilon\nu+T_p\Sigma$.

## Depends on

- [Cap of a surface](cap-of-a-surface.md)
- [Reading principal curvatures from second-order contact](../curvature-of-hypersurfaces/quadratic-contact.md)
- [Convex and strictly convex functions](../../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)

## Proof depends on

- [Regular level sets are locally graphs](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md) and [Reading principal curvatures from second-order contact](../curvature-of-hypersurfaces/quadratic-contact.md), for the graph of the surface over its tangent plane and its Hessian
- [Positive principal curvatures give a locally strictly convex graph](../curvature-of-hypersurfaces/positive-curvatures-strictly-convex-graph.md), for strict convexity of that graph near the point
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), for the minimum of the graph on a small circle
- [Coordinate projection is the inverse chart on a smooth graph](../smooth-embedded-surface-patches/smooth-graph-projection-chart.md), for the graph map being a homeomorphism onto its image

## Expansion

The proof, by cutting the strictly convex graph at a small height and describing the sublevel set radially, is in the pull-request description.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §12C, Lemma 12.9, pp. 106–107, and §13B, proof of Proposition 13.10, p. 112 (not read; unverified).
- The argument is derived here.
