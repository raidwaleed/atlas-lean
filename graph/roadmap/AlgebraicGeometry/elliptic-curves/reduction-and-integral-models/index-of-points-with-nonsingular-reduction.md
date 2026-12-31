# Index of the points with nonsingular reduction over a local field

Let $K$ be a field that is complete with respect to a discrete valuation, with valuation ring $R$, maximal ideal $\mathfrak m$ and finite residue field $k = R/\mathfrak m$. Let $E$ be the elliptic curve over $K$ given by a Weierstrass equation

$$
y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6
$$

with coefficients in $R$ and nonzero discriminant. The equation need not be minimal. Let $\tilde C$ be the projective plane cubic over $k$ whose equation is the reduction modulo $\mathfrak m$ of the homogeneous form of this equation; it may be singular.

A point $P \in E(K) \subseteq \mathbb P^2(K)$ has homogeneous coordinates that lie in $R$ and not all in $\mathfrak m$, and these are unique up to a unit of $R$. Their classes modulo $\mathfrak m$ are the homogeneous coordinates of a point $\tilde P \in \tilde C(k)$, the reduction of $P$. Let $E_0(K)$ be the set of the points $P \in E(K)$ such that $\tilde P$ is a nonsingular point of $\tilde C$.

Then $E_0(K)$ is a subgroup of finite index in $E(K)$.

## Expansion

If a line over $K$ meets $E$ in $P$, $Q$ and $T$, counted with multiplicity, then the reduced line meets $\tilde C$ in $\tilde P$, $\tilde Q$ and $\tilde T$, counted with multiplicity; the reduced line is not a component, because a Weierstrass cubic is irreducible. A line through a singular point meets the cubic there with multiplicity at least two. So if $\tilde P$ and $\tilde Q$ are nonsingular, then $\tilde T$ is nonsingular too. Since the inverse map of $E$ is given by a linear map with coefficients in $R$, this shows that $E_0(K)$ is a subgroup. It is open in $E(K)$, because the reduction of a point does not change if its coordinates change by elements of $\mathfrak m$. The set $E(K)$ is closed in $\mathbb P^2(K)$, which is compact because $k$ is finite, and it is covered by the disjoint open cosets of $E_0(K)$. So there are finitely many cosets. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Silverman's book for the finiteness of the quotient of the group of points by the points with nonsingular reduction, compare the statement with it and give the place.

## Depends on

- [Is Singular Point](../weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/is-singular-point.md), for the singular points of a projective Weierstrass cubic

## Proof depends on

- [Closed balls around zero are compact](../../../NumberTheory/p-adic-numbers/local-fields-units-and-extensions/compact-valuation-balls-in-a-local-field/closed-balls-around-zero-are-compact.md), for the compactness of $R$
- [Line Intersection Number](../weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/line-intersection-number.md), for the multiplicity of a line at a point of a cubic

## Sources

- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd edition, Graduate Texts in Mathematics 106, Springer, 2009 (not read; unverified).
