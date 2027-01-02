# Euclidean immersion dimension after multiplying by a closed disc

Let $M$ be a compact Hausdorff smooth $m$-manifold, possibly with boundary. Let $n\ge m+2$ and $k\ge 1$ be integers, and let $D^k=\{y\in\mathbb R^k:\|y\|\le 1\}$ be the closed unit disc.

Smooth the corners of $M\times D^k$ by rounding inward near $\partial M\times\partial D^k$. Write $W$ for the resulting smooth domain of dimension $m+k$ with boundary. The rounding leaves a neighborhood of $M\times\{0\}$ unchanged. If $\partial M$ is empty, take $W=M\times D^k$.

Then $M$ admits a smooth immersion into $\mathbb R^n$ if and only if $W$ admits a smooth immersion into $\mathbb R^{n+k}$. Here an immersion is a smooth map whose differential is injective at every point, including boundary points.

## Depends on

- [Compact space](../../topological-spaces/compact-space.md)
- [Hausdorff space](../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Smooth manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Boundary of a manifold](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md)
- [Product of two manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/product-of-two-manifolds.md), before rounding.
- [Immersions](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/immersions/immersion/immersion.md)

## Proof depends on

- [Existence of smooth partitions of unity](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md), for a smooth defining function of the boundary.
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md), for boundary charts after rounding.
- [Regularity of the map on tangent bundles](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/smoothness-of-tangent-maps/regularity-of-the-map-on-tangent-bundles.md)
- [Cancelling trivial summands above the dimension of the base](cancelling-trivial-summands-above-the-dimension-of-the-base.md)
- [Immersions in Euclidean space and normal bundles (Hirsch–Smale)](../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/immersions/hirsch-smale-immersion-criterion.md), including the case of a manifold with boundary.

## Expansion

Separate the geometry of the rounded product along $M\times\{0\}$ from the normal bundle criterion for immersing $M$ in the smaller Euclidean space.

## Sources

The equivalence is derived here. The following reference is for the disc product setting and dimension conventions.

- Fedor Manin and Shmuel Weinberger, *Algorithmic aspects of immersibility and embeddability*, Int. Math. Res. Not. IMRN 2024, no. 17, 12433–12454, https://doi.org/10.1093/imrn/rnae170, the proof of Theorem 4.2 in the numbering of arXiv:1812.09413v4 (not read; unverified).
