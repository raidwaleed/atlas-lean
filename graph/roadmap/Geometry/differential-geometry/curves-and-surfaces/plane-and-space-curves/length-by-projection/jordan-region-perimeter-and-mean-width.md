# A Jordan region's perimeter is at least π times its mean width

Let $J\subseteq\mathbb R^2$ be a simple closed curve, the image of a continuous injective map from the unit circle, and let $F$ be the union of $J$ and the bounded component of its complement. Let $\operatorname{per}(F)\in[0,+\infty]$ be the length of $J$ traversed once: the supremum, over finite partitions of the traversal interval, of the sums of Euclidean distances between successive points. Then

$$
\operatorname{per}(F)\ge\pi\,\mathbb E_u\,w_F(u)=\frac12\int_0^{2\pi}w_F(\cos\theta,\sin\theta)\,d\theta,
$$

where $w_F$ is the [directional width](../../../../discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/width-and-minimal-covers/directional-width.md) and $\mathbb E_u$ averages over the unit vectors $u=(\cos\theta,\sin\theta)$ with $\theta$ uniform on $[0,2\pi)$.

For every unit vector $u$, the projection $\{u\cdot x : x\in F\}$ of the filled region is an interval. It runs between the smallest and the largest value of $u\cdot x$ on the boundary curve $J$, so its length is $w_F(u)$.

## Depends on

- [Directional width](../../../../discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/width-and-minimal-covers/directional-width.md)

## Proof depends on

- [Taking the convex hull keeps the directional extremes of a compact plane set](../../../../discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/width-and-minimal-covers/convex-hull-keeps-directional-extremes.md)
- [Cauchy's perimeter formula for convex plane bodies](cauchy-perimeter-formula-for-convex-plane-bodies.md)
- [The convex hull of a closed plane path has perimeter at most its length](convex-hull-perimeter-of-a-closed-plane-path.md)

## Expansion

Add the equality case, equality exactly when $F$ is convex: in the convex case the boundary sweeps each projection interval monotonically once in each direction, and in the nonconvex case the projected variation of the boundary exceeds twice the width on an open set of directions.

## Sources

The inequality is derived here.
