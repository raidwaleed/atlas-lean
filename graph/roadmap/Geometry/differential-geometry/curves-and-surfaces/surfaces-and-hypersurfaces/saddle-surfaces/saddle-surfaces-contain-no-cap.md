# A saddle surface contains no cap

Let $\Sigma\subset\mathbb R^3$ be a smooth embedded surface, possibly with boundary and not necessarily compact, whose Gaussian curvature satisfies $K\le0$ at every point. Then $\Sigma$ contains no [cap](cap-of-a-surface.md): no embedded closed topological disc $\Delta\subseteq\Sigma$ has its boundary curve in an affine plane and the rest of the disc in one open half-space bounded by that plane.

## Depends on

- [Cap of a surface](cap-of-a-surface.md)
- [The smooth saddle condition](asymptotic-directions.md)
- [Reading principal curvatures from second-order contact](../curvature-of-hypersurfaces/quadratic-contact.md)

## Proof depends on

- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), for a maximum of a tilted squared distance on the compact cap
- [Invariance of domain for charted spaces](../../../../../Topology/general-topology/invariance-of-domain/invariance-of-domain-charted-space.md), for the interior of the cap being open in the surface and free of its boundary points
- [An interior maximum of a tilted squared distance forces positive Gaussian curvature](tilted-distance-maximum-forces-positive-curvature.md), for positive Gaussian curvature at that maximum

## Expansion

The proof, by maximizing $\langle x-c,n\rangle+\varepsilon|x-c|^2$ over the cap for a point $c$ of its plane and a small $\varepsilon>0$, is in the pull-request description.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §13B, Proposition 13.10, p. 112 (not read; unverified).
- The argument is derived here.
