# Torsion and the interchange of variation derivatives

Let $\nabla$ be a smooth connection on the tangent bundle of a smooth finite-dimensional real manifold $M$ without boundary. Let $F(s,t)$ be a smooth map from an open rectangle in $\mathbb R^2$ to $M$. Write $J=\partial_s F$, $U=\partial_t F$ and let $D_s,D_t$ denote covariant differentiation in the pullback bundle $F^*TM$. In coordinates $x^i$ with $\nabla_{\partial_i}\partial_j=\sum_k\Gamma^k_{ij}\partial_k$, a smooth field $V$ along $F$ has derivatives

$$
(D_aV)^k=\partial_a V^k+\sum_{i,j}(\Gamma^k_{ij}\circ F)\,\partial_a(x^i\circ F)\,V^j,
\qquad a\in\{s,t\}.
$$

For the torsion $T(X,Y)=\nabla_XY-\nabla_YX-[X,Y]$, one has

$$
D_sU-D_tJ=T(J,U).
$$

In particular, $\nabla$ is torsion-free if and only if $D_sU=D_tJ$ for every such variation. No rank condition is imposed on $F$.

## Depends on

- [Covariant derivative on a vector bundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/covariant-derivative/covariant-derivative-on-a-vector-bundle.md)
- [Pullback of a smooth vector bundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/smooth-vector-bundles/pullback-of-a-cn-vector-bundle.md)
- [The pointwise torsion tensor](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/torsion-of-a-tangent-connection/torsion-tensor.md)

## Proof depends on

- [Evaluating torsion on two fields](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/torsion-of-a-tangent-connection/torsion-on-vector-fields.md)
- [Extension lemma for smooth functions](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): smooth extensions of coordinate functions from a closed ball in the parameter domain.
- [Symmetry of mixed partial derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Expansion

- Independence of the pullback derivative from the choice of local frame.
- Realization of any two tangent vectors at a point as the two velocities of a smooth variation there.

## Sources

The torsion identity and criterion are derived here. For the variation notation only:

- Source: [David Tong, *General Relativity* (University of Cambridge lecture notes, §3.3.4, Eq. (3.128))][tongGRchapter3] (not read; unverified).

[tongGRchapter3]: https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S3.html
