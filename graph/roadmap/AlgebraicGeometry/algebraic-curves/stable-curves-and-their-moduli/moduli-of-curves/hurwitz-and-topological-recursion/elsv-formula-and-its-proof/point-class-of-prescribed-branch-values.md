# The point class cut out by prescribed finite branch values

Let $k,r\ge 0$ be integers and $b=k+r$. Identify effective divisors of
degree $b$ on $\mathbb P^1_{\mathbb C}$ with binary forms of degree $b$
up to nonzero scalar, by taking their zero divisors. Write $[X:Y]$ for
coordinates with $\infty=[1:0]$ and $0=[0:1]$.

Let $L_\infty\subseteq\mathbb P^b$ be the linear space of forms
$Y^k G(X,Y)$ with $G$ homogeneous of degree $r$. For distinct
$q_1,\ldots,q_r\in\mathbb C$, impose the $r$ linear conditions
$G(q_i,1)=0$ on $L_\infty$.

The resulting closed subscheme represents the point class of
$k\cdot\infty+r\cdot 0$ in $\mathrm{CH}_0(L_\infty)$: it is the single
reduced point

$$
\left[Y^k\prod_{i=1}^r(X-q_iY)\right],
$$

corresponding to $k\cdot\infty+\sum_i[q_i:1]$. For $r=0$ the product
is $1$ and $L_\infty$ itself is the point.

## Depends on

- [Projective space](../../../../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md)
- [Chow group](../../../../../intersection-theory/chow-groups-and-intersection-degrees/geometric-chow/chow-group.md)
- [Divisor scheme](../../../../../enumerative-geometry/stable-maps-and-quasimaps/hurwitz-branch-models/divisor-scheme.md)

## Proof depends on

- [Lagrange interpolation over a field](../../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md), for the lower $r$ coefficients of $G(X,1)$.
- [Flat family](../../../../../intersection-theory/chow-groups-and-intersection-degrees/geometric-chow/flat-family.md), for the family of monic forms.
- [Fibre cycle](../../../../../intersection-theory/chow-groups-and-intersection-degrees/geometric-chow/fibre-cycle.md), for the two reduced fibres.
- [Family difference zero](../../../../../intersection-theory/chow-groups-and-intersection-degrees/geometric-chow/family-difference-zero.md), to compare their classes.

## Expansion

Use the leading coefficient and the $r$ evaluations as homogeneous
coordinates. Join the resulting monic form to $X^r$ through monic forms,
without requiring the intermediate divisors to have distinct points.

## Sources

This computation is derived here by interpolation and rational equivalence.
