# The boundary Hardy space as a closure of holomorphic traces

Let $n\ge0$ be an integer and let $U$ be a subset of $\mathbb C^n$ with its Euclidean metric. On the [boundary](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md) $\partial U$ take the surface measure $\sigma$, that is, the [normalized Hausdorff measure](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure.md) of dimension $\max(2n-1,0)$ restricted to $\partial U$. For $n=0$ the boundary is empty.

Consider the functions $f:\overline U\to\mathbb C$ that are holomorphic on $U$ and continuous on $\overline U$ and whose boundary trace $f|_{\partial U}$ is square integrable for $\sigma$. The closure of the set of these traces in [$L^2(\partial U,\sigma)$](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) is the boundary Hardy space $H^2(\partial U)$. Its elements are boundary functions modulo equality almost everywhere. No continuity on the boundary is required of the limiting classes.

Here $f$ is holomorphic on $U$ if it is complex differentiable within $U$ at every point of $U$. For an open set $U$ this is the usual notion.

## Remarks

The usual setting is a bounded domain $U$ with [smooth boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md). There $\sigma$ is the ordinary surface measure, and the trace of every function that is holomorphic on $U$ and continuous on $\overline U$ is square integrable. This is not part of the formal statement.

The inner product convention here is

$$\langle f,g\rangle=\int_{\partial U} f(\zeta)\overline{g(\zeta)}\,d\sigma(\zeta).$$

This is not part of the formal statement.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.3, definition and boundary inner product, p. 165.
