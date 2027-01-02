# Space separation in an ordered geometry

Consider an [ordered geometry](axioms-of-incidence-and-betweenness.md): a set of points, with lines and planes, which are sets of points, and a relation $A * B * C$ on the points, read as: $B$ lies between $A$ and $C$. Its axioms are the following.

- (I1) Any two distinct points lie on exactly one line, and every line contains at least two points.
- (I2) Any three points that are not collinear lie in exactly one plane, and every plane contains three points that are not collinear.
- (I3) If two distinct points of a line lie in a plane, then the line is a subset of the plane.
- (I4) There are three points that are not collinear.
- (O1) If $A * B * C$, then $A$, $B$ and $C$ are three distinct collinear points, and $C * B * A$.
- (O2) For any two distinct points $A$ and $B$ there is a point $C$ with $A * B * C$.
- (O3) If $A$, $B$ and $C$ are three distinct collinear points, then exactly one of $B * A * C$, $A * B * C$ and $A * C * B$ holds.
- (O4) (Pasch's axiom) Let $A$, $B$ and $C$ be not collinear, and let $\ell$ be a line in the plane through them that contains none of them. If $\ell$ contains a point $D$ with $A * D * B$, then $\ell$ contains a point $E$ with $A * E * C$ or $B * E * C$.

Suppose in addition:

- (I5) If two distinct planes have a common point, then they have at least two common points.

Let $\alpha$ be a plane that does not contain all points. For two points $P$ and $Q$ outside $\alpha$ write $P \sim Q$ if there is no point $X$ of $\alpha$ with $P * X * Q$.

Then $\sim$ is an [equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md) on the set of points outside $\alpha$, and it has exactly two equivalence classes, which are called the two *sides* of $\alpha$.

## Expansion

Any three points outside $\alpha$ lie in some plane $\beta$, and $\beta \ne \alpha$. If $\alpha$ and $\beta$ have no common point, then no point of $\alpha$ lies between two of the three points. Otherwise, by (I5), the intersection of $\alpha$ and $\beta$ is a line, and for points of $\beta$ outside $\alpha$ the relation $\sim$ is the relation of plane separation for this line in $\beta$. In both cases $\sim$ is transitive for the three points, and at least two of them are related. So there are at most two classes. There are at least two, because for $P$ outside $\alpha$ and $D$ in $\alpha$ a point $Q$ with $P * D * Q$ is outside $\alpha$, but not in the class of $P$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hilbert's book for the theorem that a plane divides the other points of space into two regions, compare the statement and the axioms with it and give the place.

## Depends on

- [Ordered geometry: the axioms of incidence and betweenness](axioms-of-incidence-and-betweenness.md)
- [Equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)

## Proof depends on

- [Plane separation in an ordered geometry](plane-separation.md)

## Sources

- D. Hilbert, *Grundlagen der Geometrie*, Teubner, 1899 (not read; unverified).
