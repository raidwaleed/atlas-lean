# Simultaneous maximal evaluation ranks and a double-point obstruction

Let $k$ be an algebraically closed field of any characteristic and let $s\ge 1$ be an integer.
Give $R=k[x_0,x_1,y_0,y_1]$ the bigrading with $\deg x_i=(1,0)$ and $\deg y_i=(0,1)$.
For $P=([a_0:a_1],[b_0:b_1])$ put

$$
\mathfrak p_P=(a_1x_0-a_0x_1,\ b_1y_0-b_0y_1),\qquad
I(T)=\bigcap_{P\in T}\mathfrak p_P,\qquad I(\varnothing)=R.
$$

There is a nonempty Zariski-open subset of $(\mathbb P^1_k\times\mathbb P^1_k)^s$
consisting of ordered tuples of distinct points whose underlying set $Z$ is in
[multiplicity-one generic position](multiplicity-one-generic-position.md).
That is, for every $T\subseteq Z$ and all integers $i,j\ge 0$, the rank of evaluation
on $T$ in bidegree $(i,j)$ is

$$
\dim_k(R/I(T))_{(i,j)}=\min\{(i+1)(j+1),|T|\}.
$$

The rank is independent of the choice of homogeneous representatives in each factor.

For every $Z$ in this position with $s\ge 7$, put $I=I(Z)$, $I^{(2)}=\bigcap_{P\in Z}\mathfrak p_P^2$ and
$b=\lfloor s/2\rfloor+\lfloor s/3\rfloor$. Write $r_d$ for the remainder of $s$ on division
by $d$. The ordinary and symbolic squares satisfy

$$
\dim_k(I^2)_{(3,b)}\le (2-r_2)(3-r_3)
< 4(b+1)-3s\le \dim_k(I^{(2)})_{(3,b)}.
$$

In particular $(I^2)_{(3,b)}\subsetneq (I^{(2)})_{(3,b)}$.

## Depends on

- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Zariski Closure](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/affine-tangent/zariski-closure.md), in affine charts for the ordered points
- [Multiplicity-one generic position on two projective lines](multiplicity-one-generic-position.md)
- [Quotient Grading](../../../commutative-rings/homogeneous-ideals-and-their-radicals/quotient-grading.md)
- [Quotient Piece](../../../syzygies-and-resolutions/multigraded-hilbert-series/quotient-piece.md)
- [Sum, intersection and product of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)

## Proof depends on

- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md)
- [The rank of a matrix is the largest order of a nonzero minor](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-is-the-largest-order-of-a-nonzero-minor.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Ordinary powers lie in intersections of point-prime powers](point-prime-power-containment.md)

## Expansion

Separate simultaneous interpolation for simple points from the comparison in bidegree
$(3,b)$. For the latter, distinguish an upper bound on the span of products from a lower
bound obtained by counting the constant and two linear coefficients at each point.

## Sources

The simultaneous open set and the two dimension bounds are derived here. The credits
below concern the position convention and the strict-square result, not an exact formula
for the dimension of a system of double points.

- Elena Guardo, Brian Harbourne and Adam Van Tuyl, *Symbolic powers versus regular powers of ideals of general points in $\mathbb P^1\times\mathbb P^1$*, *Canadian Journal of Mathematics* 65 (2013), no. 4, 823–842, DOI: `10.4153/CJM-2012-045-3`, Zbl 1317.13046. In [arXiv:1107.4906v2](https://arxiv.org/pdf/1107.4906v2) (2012), for the position convention and the citation of Van Tuyl (2005), §2.2, p. 5 (not read; unverified); for $s\ge 7$, Theorem 3.2.4 (not read; unverified).
