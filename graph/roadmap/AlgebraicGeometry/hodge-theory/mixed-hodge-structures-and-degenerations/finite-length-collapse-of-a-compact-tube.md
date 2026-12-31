# Finite length collapse of a compact tube

Let $Y$ be a finite-dimensional Hausdorff second-countable smooth real manifold without boundary with a smooth Riemannian metric. Let $f:Y\to\mathbb C$ be smooth. For $\epsilon>0$ suppose $M=\{x:|f(x)|\le\epsilon\}$ is compact, and set $Z=f^{-1}(0)$. Suppose a smooth real vector field $v$ on an open neighbourhood of $M\setminus Z$ in $Y\setminus Z$ satisfies there

$$
df(v)=-f,\qquad \|v\|\le C |f|^\alpha
$$

for constants $C,\alpha>0$. For $x\in M\setminus Z$, follow $v$ from $x$ for time $s\ge0$ and write the result as $P_s(x)$. Put $P_s(x)=x$ on $Z$.

These maps are defined for all $s\ge0$ and extend jointly continuously to $[0,\infty]\times M$ with $P_\infty(M)\subseteq Z$. In the ambient Riemannian distance,

$$
d(P_s(x),P_\infty(x))\le (C/\alpha)|f(x)|^\alpha e^{-\alpha s}.
$$

Thus $Z$ is a deformation retract of $M$ by a homotopy fixing $Z$ throughout.

## Depends on

- [Smooth manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth vector fields](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/smooth-vector-field.md)
- [Differential at a point](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Riemannian metric in coordinates](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Integral curves on an interval](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/integral-curve-of-a-vector-field/integral-curve-on-a-set-of-times.md)
- [Riemannian extended distance](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md)
- [Homotopy relative to a subspace](../../../Topology/algebraic-topology/homotopy-theory/homotopy-relative-to-a-subspace.md)

## Proof depends on

- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Chain rule on manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/chain-rule-on-manifolds/chain-rule-for-the-derivative.md)
- [Local existence of integral curves](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/integral-curve-of-a-vector-field/local-existence-of-integral-curves.md)
- [Agreement with the maximal integral curve](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/integral-curve-of-a-vector-field/eq-on-maximal-mintegral-curve.md)
- [Escape lemma, forward in time](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-ge-maximal-mintegral-curve-not-me.md)
- [Uniform existence time on a compact set](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-pos-forall-ioo-subset-maximal-min.md)
- [The flow is continuous](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/continuous-on-maximal-mflow.md)
- [Uniform Picard existence for nearby starts](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/uniform-picard-existence-for-nearby-starts.md), in real charts.
- [Continuous dependence for a continuously differentiable field](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/continuous-on-solutions-of-cont-diff-on.md), in the same charts.
- [Length of a path](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/length-of-a-path-in-a-manifold.md)
- [The Riemannian extended metric induces the manifold topology](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/extended-metric-from-a-riemannian-metric.md)

## Expansion

Solve the scalar equation along a trajectory. Up to any finite time a trajectory from outside $Z$ stays in a compact annulus, so it continues. Integrate the speed bound from time $s$ onwards for uniform convergence. Integrating from zero bounds displacement as the initial point approaches $Z$, without assuming uniqueness for a field on $Z$.

## Sources

- The statement and argument are derived here.
