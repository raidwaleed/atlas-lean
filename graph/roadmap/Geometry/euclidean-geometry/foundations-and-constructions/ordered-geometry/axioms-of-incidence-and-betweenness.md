# Ordered geometry: the axioms of incidence and betweenness

An *ordered geometry* consists of a set, whose elements are called points, of two families of sets of points, whose members are called lines and planes, and of a ternary relation on the points, written $A * B * C$ and read as: $B$ lies between $A$ and $C$. Points are *collinear* if some line contains all of them. The following axioms hold.

Axioms of incidence:

- (I1) Any two distinct points lie on exactly one line, and every line contains at least two points.
- (I2) Any three points that are not collinear lie in exactly one plane, and every plane contains three points that are not collinear.
- (I3) If two distinct points of a line lie in a plane, then the line is a subset of the plane.
- (I4) There are three points that are not collinear.

Axioms of betweenness:

- (O1) If $A * B * C$, then $A$, $B$ and $C$ are three distinct collinear points, and $C * B * A$.
- (O2) For any two distinct points $A$ and $B$ there is a point $C$ with $A * B * C$.
- (O3) If $A$, $B$ and $C$ are three distinct collinear points, then exactly one of the relations $B * A * C$, $A * B * C$ and $A * C * B$ holds.
- (O4) (Pasch's axiom) Let $A$, $B$ and $C$ be three points that are not collinear, and let $\ell$ be a line in the plane through them that contains none of the three. If $\ell$ contains a point $D$ with $A * D * B$, then $\ell$ contains a point $E$ with $A * E * C$ or $B * E * C$.

Betweenness is strict here: by (O1), a point is not between itself and another point. All points may lie in one plane, and nothing is assumed about the intersection of two planes.

## Expansion

This page is a definition, so there is nothing to prove.

- Source-check: look in Hilbert's book and in Hartshorne's book for the axioms of incidence and of order, compare the list with them, in particular the form of (O3), whether it says exactly one or at most one, and the axioms on planes, and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Ordered metric Wu planes](../../../../Logic/model-theory/part-01/axioms-for-metric-wu-planes-and-origami-planes/is-ordered-metric-wu-plane.md)
- [Tarski's absolute plane geometry](../independence-of-the-parallel-postulate/tarski-absolute.md), where betweenness is not strict

## Sources

- D. Hilbert, *Grundlagen der Geometrie*, Teubner, 1899 (not read; unverified).
- R. Hartshorne, *Geometry: Euclid and Beyond*, Springer, 2000 (not read; unverified).
