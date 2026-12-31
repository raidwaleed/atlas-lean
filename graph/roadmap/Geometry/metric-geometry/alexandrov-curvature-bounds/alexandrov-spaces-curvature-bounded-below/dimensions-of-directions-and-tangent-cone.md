# Dimensions of the space of directions and tangent cone

Let $X$ be an Alexandrov space of curvature at least $\kappa\in\mathbb R$ with Hausdorff dimension $2\le n<\infty$. For every $p\in X$,

$$
\dim_H(\Sigma_pX)=n-1,\qquad \dim_H(T_pX)=n,
$$

where $\Sigma_pX$ is the completed space of directions, $T_pX$ is its Euclidean cone and $\dim_H$ denotes Hausdorff dimension.

## Depends on

- [Alexandrov space of curvature bounded below](alexandrov-space-curvature-bounded-below.md)
- [Existence of angles under a lower curvature bound](angles-in-curvature-bounded-below.md)
- [Space of directions as a metric completion](completed-space-of-directions.md)
- [Metric tangent cone at a point](metric-tangent-cone.md)

## Proof depends on

- [Packing bound for small balls in an Alexandrov space](packing-bound-for-small-balls.md)
- [Hausdorff dimensions of a Euclidean cone and its base](dimension-of-a-euclidean-cone-and-its-base.md)
- [Hausdorff dimension cannot drop in the tangent cone](hausdorff-dimension-cannot-drop-in-the-tangent-cone.md)
- [Model Angle of ne zero](../four-point-comparison/angle-formulas-bounds-and-symmetries/model-angle-of-ne-zero.md) and [Model Angle zero left](../four-point-comparison/angle-formulas-bounds-and-symmetries/model-angle-zero-left.md), the cosine laws of the model planes, for the limit of small hinges

## Related results

- [Local strainer index and Hausdorff dimension](local-strainer-dimension.md) and [comparison strainers](comparison-strainers.md): an earlier outline of
  this proof lifted a strainer from the space of directions to $X$; the proof meant here does not use strainers.
- [Curvature of the space of directions](curvature-of-the-space-of-directions.md) and [nonnegative curvature of the tangent cone](nonnegative-curvature-of-the-tangent-cone.md): the
  curvature bounds for these two spaces.

## Expansion

The steps for the upper bounds have pages, listed above. Separated finite sets in the unit ball of the cone are lifted to small balls around $p$ along
geodesics, where the packing bound applies; so the unit ball of the cone satisfies a packing bound with the exponent $n$, and the page on cones gives
$\dim_H(T_pX)\le n$ and $\dim_H(\Sigma_pX)\le n-1$. The lower bounds follow from the page on the lower dimension bound for the cone. No further steps need
pages.

## Sources

- Yu. Burago, M. Gromov and G. Perelman, [*A. D. Alexandrov spaces with curvature bounded below*](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/386.pdf), Russian Math. Surveys 47:2 (1992), §§6.1–6.5, pp. 20–21, and Corollary 7.11 with its proof, p. 26.
