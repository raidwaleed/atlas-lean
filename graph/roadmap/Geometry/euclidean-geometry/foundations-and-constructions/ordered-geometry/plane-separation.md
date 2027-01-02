# Plane separation in an ordered geometry

Consider an [ordered geometry](axioms-of-incidence-and-betweenness.md): a set of points, with lines and planes, which are sets of points, and a relation $A * B * C$ on the points, read as: $B$ lies between $A$ and $C$. Its axioms are the following.

- (I1) Any two distinct points lie on exactly one line, and every line contains at least two points.
- (I2) Any three points that are not collinear lie in exactly one plane, and every plane contains three points that are not collinear.
- (I3) If two distinct points of a line lie in a plane, then the line is a subset of the plane.
- (I4) There are three points that are not collinear.
- (O1) If $A * B * C$, then $A$, $B$ and $C$ are three distinct collinear points, and $C * B * A$.
- (O2) For any two distinct points $A$ and $B$ there is a point $C$ with $A * B * C$.
- (O3) If $A$, $B$ and $C$ are three distinct collinear points, then exactly one of $B * A * C$, $A * B * C$ and $A * C * B$ holds.
- (O4) (Pasch's axiom) Let $A$, $B$ and $C$ be not collinear, and let $\ell$ be a line in the plane through them that contains none of them. If $\ell$ contains a point $D$ with $A * D * B$, then $\ell$ contains a point $E$ with $A * E * C$ or $B * E * C$.

Let $\alpha$ be a plane and let $\ell$ be a line with $\ell \subseteq \alpha$. For two points $P$ and $Q$ of $\alpha \setminus \ell$ write $P \sim Q$ if there is no point $X$ of $\ell$ with $P * X * Q$.

Then $\sim$ is an [equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md) on $\alpha \setminus \ell$, and it has exactly two equivalence classes, which are called the two *sides* of $\ell$ in $\alpha$.

## Expansion

First one shows that a line $\ell$ in the plane of three points $A$, $B$ and $C$ that are not collinear, which contains none of the three, cannot contain a point $D$ between $A$ and $B$, a point $E$ between $B$ and $C$ and a point $F$ between $C$ and $A$. Suppose that it does. By (O3) one may assume, after a change of the names, that $D * E * F$. The line through $B$ and $C$ contains the point $E$ between $D$ and $F$, but it meets the line through $A$ and $D$ only in $B$ and the line through $A$ and $F$ only in $C$. By (O3) $B$ is not between $A$ and $D$, and $C$ is not between $A$ and $F$. This contradicts Pasch's axiom for the points $A$, $D$ and $F$. For three points of $\alpha \setminus \ell$ that are not collinear, transitivity is then Pasch's axiom, and the remark just made shows that two of the three points are on the same side. If the three points are distinct and lie on one line $m$, choose a point $D$ of $\ell$ that is not on $m$ and a point $S$ with $D * P * S$, where $P$ is one of the three. Then $S$ is not on $m$ and $S \sim P$, and with the help of $S$ the claims follow from the case of points that are not collinear. So there are at most two classes. There are at least two, because $\alpha$ contains a point $P$ that is not on $\ell$, and for a point $D$ of $\ell$ a point $Q$ with $P * D * Q$ is in $\alpha \setminus \ell$, but not in the class of $P$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hartshorne's book for the plane separation theorem, compare the statement and the axioms with it and give the place.

## Depends on

- [Ordered geometry: the axioms of incidence and betweenness](axioms-of-incidence-and-betweenness.md)
- [Equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)

## Proof depends on

None.

## Related topics

- [Space separation in an ordered geometry](space-separation.md)

## Sources

- R. Hartshorne, *Geometry: Euclid and Beyond*, Springer, 2000 (not read; unverified).
- D. Hilbert, *Grundlagen der Geometrie*, Teubner, 1899 (not read; unverified).
