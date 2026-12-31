# Gauge coordinates on any open convex planar domain

Let $U$ be a nonempty open convex subset of the Euclidean plane
$\mathbb R^2$. Fix $a\in U$, put $V=U-a$ and let $p$ be the dilation
gauge of $V$:

$$
p(z)=\inf\{t>0:z\in tV\},\qquad tV=\{tv:v\in V\}.
$$

The following maps are well defined and inverse homeomorphisms:

$$
\begin{aligned}
F:U&\longrightarrow\mathbb R^2, & x&\longmapsto\frac{x-a}{1-p(x-a)},\\
G:\mathbb R^2&\longrightarrow U, & y&\longmapsto a+\frac{y}{1+p(y)}.
\end{aligned}
$$

The domain need not be bounded. The formulas also apply when $p(z)=0$
for some $z\ne 0$, including when $U$ is the whole plane.

## Depends on

- [Convex set](../../convex-set.md)
- [The dilation gauge of a set](../../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/minkowski-functionals/the-dilation-gauge-of-a-set.md)
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): a ball about zero contained in $V$.

## Expansion

Identify the strict unit sublevel set of the gauge and check both
compositions without dividing by the gauge itself.

## Sources

The formulas for the two homeomorphisms are derived here.
