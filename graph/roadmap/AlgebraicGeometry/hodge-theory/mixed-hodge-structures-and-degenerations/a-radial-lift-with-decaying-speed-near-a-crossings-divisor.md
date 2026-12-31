# A radial lift with decaying speed near a crossings divisor

Let $Y$ be a Hausdorff second-countable complex manifold of complex dimension $m\ge1$, with a smooth Riemannian metric on the underlying real manifold. Suppose $f:Y\to\mathbb C$ is holomorphic with nonempty compact zero set $Z$. At each point of $Z$ assume that in some holomorphic coordinates $f=z_1\cdots z_r$ with $1\le r\le m$, allowing $r$ to vary.

There exist an open neighbourhood $W$ of $Z$, a constant $C>0$ and a smooth real vector field $v$ on $W\setminus Z$ satisfying

$$
df_y(v_y)=-f(y),\qquad \|v_y\|\le C|f(y)|^{1/m}.
$$

In particular the field extends continuously by zero on $Z$.

## Depends on

- [Smooth manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth vector fields](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/smooth-vector-field.md)
- [Differential at a point](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Riemannian metric in coordinates](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Smooth partitions of unity](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [Continuous functions on a compact space are bounded](../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)

## Expansion

Off the zero set, distribute the logarithmic radial velocity among the first $r$ coordinates with weights proportional to $|z_j|^{-2}$. In the Euclidean norm the squared speed is the reciprocal of their sum before normalization. Use relatively compact charts before comparing norms. The equation for the differential and the speed bound both survive convex combinations.

## Sources

- The statement and argument are derived here.
