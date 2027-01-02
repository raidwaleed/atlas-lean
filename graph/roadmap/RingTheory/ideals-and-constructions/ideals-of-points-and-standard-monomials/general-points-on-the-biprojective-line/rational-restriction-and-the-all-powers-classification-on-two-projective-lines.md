# Rational restriction and equality of all symbolic and ordinary powers

Let $k$ be an algebraically closed field of arbitrary characteristic. Let $Z$ consist of
$s\ge 1$ distinct points of $\mathbb P^1_k\times\mathbb P^1_k$ in
[multiplicity-one generic position](multiplicity-one-generic-position.md).
In $R=k[x_0,x_1,y_0,y_1]$ the $x$ variables have degree $(1,0)$ and the $y$ variables
degree $(0,1)$. For $P=([a_0:a_1],[b_0:b_1])$ write

$$
\mathfrak p_P=(a_1x_0-a_0x_1,\ b_1y_0-b_0y_1),\qquad
I(T)=\bigcap_{P\in T}\mathfrak p_P,\qquad I(\varnothing)=R.
$$

The position hypothesis means that $\dim_k(R/I(T))_{(i,j)}=\min\{(i+1)(j+1),|T|\}$
for every subset $T\subseteq Z$ and all integers $i,j\ge 0$. It holds on a nonempty
Zariski-open set of ordered configurations. Distinctness alone is not the hypothesis.

Put $I=I(Z)$. For each integer $m\ge 1$, the ordinary power $I^m$ is the product of $m$
copies of $I$, and the symbolic power here is $I^{(m)}=\bigcap_{P\in Z}\mathfrak p_P^{\,m}$.
Then

$$
\bigl(\forall m\ge 1,\ I^{(m)}=I^m\bigr)
\quad\Longleftrightarrow\quad s\in\{1,2,3,5\}.
$$

In the three- and five-point cases, this equality has the following restriction property.
Write $s=2h+1$ with $h=1$ or $2$. Order the factors either way, writing $x$ for the
coordinates of the first factor and $y$ for those of the second. The unique curve of
bidegree $(1,h)$ through $Z$ is a graph over the second line. Let $H$ be a
binary form of degree $s$ on that line cutting out the projected points once each.
For integers $0\le a\le b$, the restrictions of products of $m$ forms in $I$ of total
bidegree $(a,b)$ span exactly

$$
H^m k[y_0,y_1]_{ha+b-sm},
$$

where the subscript denotes ordinary homogeneous degree and a negative degree gives
the zero space. Restriction substitutes the two degree-$h$ coordinates of the graph
for $x_0,x_1$.

## Depends on

- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Multiplicity-one generic position on two projective lines](multiplicity-one-generic-position.md)
- [Quotient Grading](../../../commutative-rings/homogeneous-ideals-and-their-radicals/quotient-grading.md)
- [Quotient Piece](../../../syzygies-and-resolutions/multigraded-hilbert-series/quotient-piece.md)
- [Sum, intersection and product of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)

## Proof depends on

- [Simultaneous maximal evaluation ranks and a double-point obstruction](simultaneous-maximal-evaluation-ranks-and-a-double-point-obstruction.md)
- [Ordinary powers lie in intersections of point-prime powers](point-prime-power-containment.md)
- [Power noncontainment for a square number of points](square-cardinality-noncontainment.md), with $t=2$ and $n=1$
- [Strict containment of the ordinary square for six points](six-point-strict-square-containment.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Polynomial rings in any set of variables over a unique factorization domain are unique factorization domains](../../../factorization-domains/factorization-in-polynomial-rings/polynomials-in-several-variables-over-a-field.md)

## Expansion

Separate restriction to the graph from division by its equation in the residual bidegree.
The three- and five-point cases require every multiplicity, whereas a single unequal pair
of powers suffices at each excluded cardinality.

## Related results

- [The symbolic power of a prime ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/symbolic-powers-of-prime-ideals/symbolic-power.md) uses localization at a prime. The ideal of the whole set need not be prime.
- [The Hilbert-function drop records the separator degrees](../separators-of-fat-point-ideals/hilbert-function-and-separator-degrees.md) concerns fat points in ordinary projective space.
- [Waldschmidt constant and resurgences of independent points](../symbolic-powers-of-independent-projective-points/waldschmidt-constant-and-resurgences.md) uses the standard grading and linearly independent points.

## Sources

The restriction property and the argument for the classification are derived here.
The following credit is for the original equivalence and conventions.

- Elena Guardo, Brian Harbourne and Adam Van Tuyl, *Symbolic powers versus regular powers of ideals of general points in $\mathbb P^1\times\mathbb P^1$*, *Canadian Journal of Mathematics* 65 (2013), no. 4, 823–842, DOI: `10.4153/CJM-2012-045-3`, Zbl 1317.13046. In [arXiv:1107.4906v2](https://arxiv.org/pdf/1107.4906v2) (2012), Theorem 1.2, p. 2 (not read; unverified); §§2.1–2.2, pp. 3–6 (not read; unverified); §§3.1–3.2 and the proof of Theorem 1.2, pp. 11–19 (not read; unverified).
