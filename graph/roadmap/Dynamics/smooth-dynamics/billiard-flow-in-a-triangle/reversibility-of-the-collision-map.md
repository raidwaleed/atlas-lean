# Reversibility of the collision map in a triangle

Let $Q \subset \mathbb C$ be the interior of a nondegenerate triangle. Use the open sides $j \in \{0,1,2\}$ and the direction reflections
$R_j$ of a [billiard chain](billiard-chain-in-a-triangle.md). An outgoing state $x=(p,j,d)$ consists of a point $p$ on open side $j$ and a
unit direction $d\in S^1$ with $p+u d\in Q$ for all sufficiently small $u>0$. Write $X$ for the set of these states and put

$$
I(p,j,d)=(p,j,-R_j(d)).
$$

The reversed state uses the negative of the incoming direction that would reflect to $d$ at $p$.

Let $D\subseteq X$ consist of states whose first positive boundary hit is not a vertex. For $x\in D$, write $\ell(x)$ for the flight time
and $T(x)$ for the value of the [boundary return map](../elliptic-billiards-and-poncelet-orbits/boundary-return-map-of-a-convex-billiard.md)
with the side index included: if $q=p+\ell(x)d$ lies on open side $k$, then $T(x)=(q,k,R_k(d))$.

**Theorem.** The map $I$ is an involution of $X$. The collision map with time

$$
F(t,x)=(t+\ell(x),T(x))
$$

is a bijection from $\mathbb R\times D$ onto $\mathbb R\times I(D)$, with inverse

$$
F^{-1}(s,y)=\bigl(s-\ell(I(y)),I(T(I(y)))\bigr).
$$

Thus a collision with given time and outgoing state has at most one regular successor and at most one regular predecessor.
The predecessor is missing exactly when the ray from the reversed state hits a vertex first.

## Depends on

- [Billiard chain in a triangle](billiard-chain-in-a-triangle.md)
- [Boundary return map of a convex planar billiard](../elliptic-billiards-and-poncelet-orbits/boundary-return-map-of-a-convex-billiard.md)

## Proof depends on

- [First exit from a triangle and reflection at a side](first-exit-and-reflection.md)
- [Reflecting twice restores a point](../../../Geometry/euclidean-geometry/distances-and-projections/reflections-in-affine-subspaces/reflecting-twice-restores-a-point.md),
  for reflection in a line through the origin in the velocity plane

## Expansion

Give the equivalence of the complex formula for $R_j$ and the normal-component reflection in the boundary return map a page of its own.

## Sources

The partial bijection with collision times and side indices is derived here. The proof is in the commit message.

- [Serge Tabachnikov, *Geometry and Billiards* (AMS, 2005; author's preprint, Chapter 1, pp. 1–2, and Chapter 3, p. 33)][tabachnikov2005geometryBilliards],
  for the reflection law, the exclusion of corners and the outgoing convention for smooth tables.

[tabachnikov2005geometryBilliards]: https://doi.org/10.1090/stml/030
