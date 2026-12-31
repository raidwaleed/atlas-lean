# Recession vectors as limits of rescaled displacements

Let $C$ be a nonempty closed convex subset of a real normed space $E$. Fix any $x\in E$, not necessarily in $C$. A vector $v\in E$ is a *recession vector* of $C$ if $z+rv\in C$ for every $z\in C$ and every real $r\ge 0$.

The recession vectors of $C$ are exactly the limits in norm

$$
v=\lim_{n\to\infty} t_n(y_n-x)
$$

where $y_n\in C$ and the positive real numbers $t_n$ tend to zero.

Whenever $t_n(y_n-x)\to v$ as above, fix $z\in C$ and $r\ge 0$. For all sufficiently large $n$, the segment from $z$ to $y_n$ has a unique point at distance $r\|v\|$ from $z$. These points converge to $z+rv$. This includes $v=0$, when the points are all $z$.

## Depends on

- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [The metric induced by a norm](../../../../Analysis/banach-spaces/normed-spaces/normed-vector-spaces-and-scalar-multiplication/norm-induced-metric.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Convex set](../../convex-set.md)
- [A segment in an affine space](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/segments-and-betweenness-in-affine-spaces/a-segment-in-an-affine-space.md)
- [Convergence in a metric space](../../../../Analysis/sequences-and-series/limits-of-real-sequences/pseudometric-limit.md)

## Proof depends on

- [Normalisation of a vector](../../../../Analysis/banach-spaces/normed-spaces/normalisation-of-a-vector/dividing-by-the-length-of-a-vector.md)
- A closed set contains the limit of any convergent sequence eventually in it (Mathlib, `IsClosed.mem_of_tendsto`).
- The sequence $1/(n+1)$ tends to zero (Mathlib, `tendsto_one_div_add_atTop_nhds_zero_nat`).

## Expansion

A useful prerequisite is the continuity of $u\mapsto u/\|u\|$ at each nonzero vector in a real normed space.

## Sources

The sequential criterion with its fixed-distance segment limit is derived here. For conventions on convexity, segments and convergence: the mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Convex`, `affineSegment` and `Metric.tendsto_atTop`.
