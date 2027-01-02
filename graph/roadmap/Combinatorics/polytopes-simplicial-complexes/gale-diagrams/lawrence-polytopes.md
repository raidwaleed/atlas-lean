# Gale transforms of Lawrence polytopes

Let $m \ge 1$ and $k \ge 1$ be integers, let $a_1, \dots, a_m$ be vectors in $\mathbb{R}^k$, all different from $0$, which need not be different from each other, and let $e_1, \dots, e_m$ be the standard basis of $\mathbb{R}^m$. The *Lawrence polytope* of $a_1, \dots, a_m$ is the convex hull of the $2m$ points

$$p_i = (a_i, e_i) \quad \text{and} \quad q_i = (0, e_i) \qquad (1 \le i \le m)$$

in $\mathbb{R}^k \times \mathbb{R}^m$. Let $D$ be the space of the vectors $\lambda \in \mathbb{R}^m$ with $\sum_i \lambda_i a_i = 0$, and let $r$ be its dimension. Then the [Gale transforms](gale-transform.md) of the points $p_1, \dots, p_m, q_1, \dots, q_m$, in this order, are exactly the families

$$w_1, \dots, w_m, -w_1, \dots, -w_m ,$$

where $w_i = (b_1(i), \dots, b_r(i)) \in \mathbb{R}^r$ for a basis $b_1, \dots, b_r$ of $D$.

## Expansion

Let $\lambda, \mu \in \mathbb{R}^m$. The equation $\sum_i \lambda_i p_i + \sum_i \mu_i q_i = 0$ says that $\sum_i \lambda_i a_i = 0$ and $\mu = -\lambda$, and then the sum of all the coefficients is $0$. So the space of affine dependences of the $2m$ points is the set of the vectors $(\lambda, -\lambda)$ with $\lambda \in D$, and its bases are the families $(b_1, -b_1), \dots, (b_r, -b_r)$, where $b_1, \dots, b_r$ is a basis of $D$. The $2m$ points are the vertices of the Lawrence polytope: otherwise one of them lies in the convex hull of the others, and there is an affine dependence $(\lambda, -\lambda)$ with exactly one positive coefficient. Then $\lambda$ has exactly one nonzero coordinate, and so some $a_i$ is $0$, which is excluded. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Ziegler's book and in the article of Bayer and Sturmfels for Lawrence polytopes and for the construction that adds the negatives of the vectors of a Gale transform, compare the statement with them, in particular the definition of a Lawrence polytope, and give the places.

## Depends on

- [Gale transform](gale-transform.md), for the notion
- [Convex hull as the smallest convex superset](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md), for the Lawrence polytope
- [Basis of a vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md), for the bases of $D$
- [Dimension of a finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md), for $r$

## Proof depends on

- [Membership in the space of affine dependences](mem-affine-dependences.md), for the two equations
- [Vector configurations that are Gale transforms of polytopes](gale-transforms-of-polytopes.md), for the signed-dependence test in its proof idea

## Sources

- G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995 (not read; unverified).
- M. Bayer and B. Sturmfels, *Lawrence polytopes*, Canadian Journal of Mathematics 42 (1990), 62–79 (not read; unverified).
