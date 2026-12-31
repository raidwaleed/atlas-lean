# A compact saddle surface with boundary in a plane lies in that plane

Let $\Sigma\subset\mathbb R^3$ be a compact smooth embedded surface with [boundary](../../../differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md) $\partial\Sigma$, and suppose $\Sigma$ is saddle: its Gaussian curvature satisfies $K\le0$ at every point. If $\partial\Sigma$ lies in an affine plane $\Pi$, then $\Sigma\subseteq\Pi$.

When $\partial\Sigma$ is empty the hypothesis on the boundary holds for every plane, so the conclusion says that $\Sigma$ is empty: a nonempty compact surface without boundary is never saddle.

## Depends on

- [The smooth saddle condition](asymptotic-directions.md)
- [Reading principal curvatures from second-order contact](../curvature-of-hypersurfaces/quadratic-contact.md)
- [Boundary of a manifold](../../../differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), for a maximum of a tilted squared distance on the compact surface
- [An interior maximum of a tilted squared distance forces positive Gaussian curvature](tilted-distance-maximum-forces-positive-curvature.md), for positive Gaussian curvature at that maximum

## Expansion

The proof, by maximizing $\langle x-c,n\rangle+\varepsilon|x-c|^2$ over the surface for a point $c$ of the plane and a small $\varepsilon>0$, is in the pull-request description.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §13B, Lemma 13.6 and Proposition 13.10, pp. 111–112 (not read; unverified).
- The argument is derived here.
