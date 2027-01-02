# Collineations of a Desarguesian projective plane are transitive on ordered quadrangles

Let $\Pi$ be a [Desarguesian](desargues-configuration-and-theorem.md) [projective plane](../synthetic-projective-plane.md). An *ordered quadrangle* of $\Pi$ is a sequence $(P_1, P_2, P_3, P_4)$ of points of $\Pi$ such that no line contains three of the points with different indices. A *collineation* of $\Pi$ is a bijection of the set of points onto itself that maps lines onto lines and whose inverse does so too.

For any two ordered quadrangles $(P_1, P_2, P_3, P_4)$ and $(Q_1, Q_2, Q_3, Q_4)$ of $\Pi$ there is a collineation $\varphi$ of $\Pi$ with

$$\varphi(P_i) = Q_i \qquad (1 \le i \le 4).$$

## Remarks

For the projective plane over a commutative field, the page on [projectivities and projective frames](../../projective-transformations-and-cross-ratio/fundamental-theorem-of-projective-frames.md) states more: there is a collineation as above that is a projectivity, and it is the only projectivity with this property.

## Expansion

Take the plane over a division ring $D$, with points the lines through the origin of $D^3$. The first three points of a quadrangle are spanned by a basis of $D^3$, and this basis can be scaled so that the fourth point is spanned by the sum of its three vectors. Two such bases correspond under a linear bijection of $D^3$, and this bijection induces the collineation. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hartshorne's book for the action of the collineations of a Desarguesian plane on the quadruples of points of which no three are collinear, compare the statement with it and give the place.

## Depends on

- [Synthetic projective plane](../synthetic-projective-plane.md)
- [Desargues's theorem](desargues-configuration-and-theorem.md), for the definition of a Desarguesian plane

## Proof depends on

- [Coordinatization of Desarguesian projective planes](desarguesian-projective-plane-coordinates.md)
- [Collineations and semilinear isomorphisms](../../projective-transformations-and-cross-ratio/collineation-and-semilinear-map.md)

## Sources

- R. Hartshorne, *Foundations of Projective Geometry*, W. A. Benjamin, 1967 (not read; unverified).
