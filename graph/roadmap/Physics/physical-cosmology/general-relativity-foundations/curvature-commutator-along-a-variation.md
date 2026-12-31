# Curvature and the commutator along a variation

Let $M$ be a smooth finite-dimensional real manifold without boundary, with a smooth connection $\nabla$ on $TM$. Use the curvature convention

$$
R(X,Y)Z=\nabla_X\nabla_Y Z-\nabla_Y\nabla_X Z-\nabla_{[X,Y]}Z
$$

for smooth vector fields $X,Y,Z$ on $M$. Let $F(s,t)$ be a smooth map from an open rectangle in $\mathbb R^2$ to $M$. Put $U=\partial_t F$ and $J=\partial_s F$. For every smooth section $V$ of $F^*TM$, the pullback derivatives satisfy

$$
D_tD_sV-D_sD_tV=R(U,J)V.
$$

This holds also where $dF$ drops rank. Neither torsion-freeness nor a geodesic hypothesis is required.

## Depends on

- [Torsion and the interchange of variation derivatives](variation-derivative-symmetry.md): the pullback derivatives $D_s,D_t$.
- [Curvature of a covariant derivative on extensions](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/extend-curvature.md)

## Proof depends on

- [Curvature of a connection in coordinates](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/curvature.md)
- [Extension lemma for smooth functions](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md)
- [Symmetry of mixed partial derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Expansion

- Equality of the curvature of the pullback connection and the pullback of the curvature tensor.

## Sources

The commutator identity is derived here. For the curvature sign only:

- Source: [David Tong, *General Relativity* (University of Cambridge lecture notes, §3.2.2, Eq. (3.106))][tongGRchapter3] (not read; unverified).

[tongGRchapter3]: https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S3.html
