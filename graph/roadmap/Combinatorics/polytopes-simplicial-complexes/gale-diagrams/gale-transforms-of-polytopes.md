# Vector configurations that are Gale transforms of polytopes

Let $n \ge 1$ and $r \ge 0$ be integers, and let $g_1, \dots, g_n$ be vectors in $\mathbb{R}^r$, which need not be different. The following two statements are equivalent.

1. There are points $v_1, \dots, v_n$ in a finite-dimensional real vector space such that $g_1, \dots, g_n$ is a [Gale transform](gale-transform.md) of them and such that, for every $i$, the point $v_i$ does not lie in the convex hull of the points $v_j$ with $j \ne i$.
2. The vectors $g_1, \dots, g_n$ span $\mathbb{R}^r$, their sum is $0$, and for every nonzero linear functional $\varphi \colon \mathbb{R}^r \to \mathbb{R}$ there are at least two indices $i$ with $\varphi(g_i) > 0$.

The condition on the points in the first statement says that $v_1, \dots, v_n$ are $n$ different points and that they are the vertices of their convex hull. For $n = 1$ the convex hull of no points is the empty set.

## Expansion

Let $D \subseteq \mathbb{R}^n$ be the set of the vectors $(\varphi(g_1), \dots, \varphi(g_n))$, where $\varphi$ runs through the linear functionals on $\mathbb{R}^r$. The vectors $g_i$ are a Gale transform of points $v_i$ exactly when they span $\mathbb{R}^r$ and $D$ is the space of affine dependences of these points. If the sum of the $g_i$ is $0$, then every vector in $D$ has coordinate sum $0$, and $D$ is the space of affine dependences of the images $v_1, \dots, v_n$ of the standard basis vectors in the quotient space $\mathbb{R}^n / D$. For such points $v_i$ lies in the convex hull of the others exactly when some $\lambda \in D$ has $\lambda_i > 0$ and $\lambda_j \le 0$ for all $j \ne i$: the convex coefficients of the other points are then $-\lambda_j / \lambda_i$, and conversely one takes $\lambda_i = 1$ and the negatives of the convex coefficients. A nonzero vector in $D$ has coordinate sum $0$, so it has at least one positive coordinate. So no $v_i$ lies in the convex hull of the others exactly when every nonzero vector in $D$ has at least two positive coordinates. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Grünbaum's book and in Ziegler's book for the conditions on a Gale diagram or a Gale transform of a polytope, compare the statement with them, in particular the condition on open half-spaces and the treatment of points that are not vertices, and give the places.

## Depends on

- [Gale transform](gale-transform.md), for the notion
- [Convex hull as the smallest convex superset](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md), for convex hulls
- [Membership in hulls detects indices](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-independence/membership-in-hulls-detects-indices.md), for the condition on the points, which is called convex independence there
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md), for the second statement
- [Linear functionals valued in the scalars](../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/the-algebraic-dual-of-a-module/linear-functionals-valued-in-the-scalars.md), for linear functionals

## Proof depends on

- [Space of affine dependences](affine-dependences.md), for $D$
- [The vectors of a Gale transform sum to zero](sum-gale-transform.md), for the second condition
- [Extreme points of a convex hull lie in the generating set](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/extreme-points-of-convex-hull-lie-in-generating-set.md), for the absence of other vertices

## Related topics

- [Dimension of the space of affine dependences](finrank-affine-dependences.md)

## Sources

- B. Grünbaum, *Convex Polytopes*, 2nd ed., Springer, 2003 (not read; unverified).
- G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995 (not read; unverified).
