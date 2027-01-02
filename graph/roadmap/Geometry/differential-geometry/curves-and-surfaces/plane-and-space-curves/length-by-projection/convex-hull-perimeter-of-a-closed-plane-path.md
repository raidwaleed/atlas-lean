# The convex hull of a closed plane path has perimeter at most its length

Let $a<b$ and let $c:[a,b]\to\mathbb R^2$ be continuous with $c(a)=c(b)$. Its length $L(c)\in[0,+\infty]$ is the supremum, over finite partitions of $[a,b]$, of the sums of Euclidean distances between successive points; repeated visits count. Suppose the convex hull $H$ of the trace $c([a,b])$ has nonempty interior. Then $H$ is compact and convex, and

$$
\operatorname{per}(H)\le L(c),
$$

where $\operatorname{per}(H)$ is the length of a once-around traversal of the boundary of $H$.

In particular, let $J\subseteq\mathbb R^2$ be a simple closed curve, the image of a continuous injective map from the unit circle. Then the convex hull of $J$ has nonempty interior, and its perimeter is at most the length of $J$ traversed once. So replacing a simple closed curve by the boundary of its convex hull cannot increase its length.

## Depends on

- [Convex set](../../../../convex-geometry/convex-set.md)
- [The convex hull of a subset](../../../../convex-geometry/convex-hulls/convex-hull-operator.md)

## Proof depends on

- [Convex hull of a compact set is compact](../../../../convex-geometry/exposed-and-extreme-faces/straszewicz-s-theorem/convex-hull-of-compact.md)
- [Taking the convex hull keeps the directional extremes of a compact plane set](../../../../discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/width-and-minimal-covers/convex-hull-keeps-directional-extremes.md)
- [A closed plane path's shadow travels at least twice its width](closed-path-shadow-covers-twice-the-width.md)
- [Cauchy's perimeter formula for convex plane bodies](cauchy-perimeter-formula-for-convex-plane-bodies.md)
- [Length seen from a random direction](directional-variation.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2E, Exercise 2.16, p. 21, and its semisolution, p. 187 (not read; unverified), for a simple closed curve.

The bound for an arbitrary closed path, and its proof from the pages above, are derived here.
