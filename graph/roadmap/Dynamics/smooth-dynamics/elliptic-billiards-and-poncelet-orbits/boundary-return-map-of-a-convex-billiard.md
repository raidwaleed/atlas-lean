# Boundary return map of a convex planar billiard

Let the [billiard table](../undecidable-billiard-trajectory-problems/is-billiard-table.md) $B$ be a nonempty bounded [convex](../../../Geometry/convex-geometry/convex-set.md) open subset of $\mathbb R^2$ with piecewise $C^\infty$ boundary of length $L$. Orient the boundary with $B$ to the left and write $q(s)$ for its arclength parametrization, with $s$ taken modulo $L$.

A boundary point $q$ is *regular* when $B$ has an [inward unit normal](../undecidable-billiard-trajectory-problems/is-inward-unit-normal.md) $\nu(q)$ at $q$. The other boundary points are called corners here. At a regular boundary point $q$ let $\tau(q)$ be the oriented unit tangent, so that a counterclockwise quarter turn takes $\tau(q)$ to $\nu(q)$. The collision section consists of the pairs $(q,v)$ of a regular boundary point $q$ and an outgoing unit velocity

$$
v=\cos\theta\,\tau(q)+\sin\theta\,\nu(q),\qquad 0<\theta<\pi.
$$

The angle is measured from the tangent, not from the normal.

The **collision map** $T$ is a partial map on this section. It is defined at exactly those $(q,v)$ for which there is a time $t>0$ such that $q+uv\in B$ for $0\lt u\lt t$ and $q'=q+tv$ is a regular boundary point. This $t$ is unique, because the open set $B$ contains none of its boundary points. Then

$$
T(q,v)=\bigl(q',v-2\langle v,\nu(q')\rangle\nu(q')\bigr).
$$

The returned velocity is the one immediately after the impact. A flight that first meets the boundary at a corner has no image under $T$.

On its domain, $T$ is the first return to the collision section under unit-speed motion with elastic reflection. For a smooth [strictly convex](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/strict-convexity-of-a-set/positive-mixtures-of-distinct-points.md) table the section is the open cylinder $(\mathbb R/L\mathbb Z)\times(0,\pi)$ in the coordinates $(s,\theta)$. This is not part of the definition.

See [Regular Path](../undecidable-billiard-trajectory-problems/regular-path.md) for the straight motion and reflection rule.

## Related results

- [Billiard Flow](../undecidable-billiard-trajectory-problems/billiard-flow.md), for evolution between interior states rather than the boundary section.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=12), PDF of 20 February 2010, §2.5, pp. 12–13, for the outgoing velocity, first return and tangent angle. Here the boundary coordinate has period $L$ instead of $2\pi$.
