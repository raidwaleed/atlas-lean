# Linear orders on a line of an ordered geometry

Consider an [ordered geometry](axioms-of-incidence-and-betweenness.md): a set of points, with lines and planes, which are sets of points, and a relation $A * B * C$ on the points, read as: $B$ lies between $A$ and $C$. Its axioms are the following.

- (I1) Any two distinct points lie on exactly one line, and every line contains at least two points.
- (I2) Any three points that are not collinear lie in exactly one plane, and every plane contains three points that are not collinear.
- (I3) If two distinct points of a line lie in a plane, then the line is a subset of the plane.
- (I4) There are three points that are not collinear.
- (O1) If $A * B * C$, then $A$, $B$ and $C$ are three distinct collinear points, and $C * B * A$.
- (O2) For any two distinct points $A$ and $B$ there is a point $C$ with $A * B * C$.
- (O3) If $A$, $B$ and $C$ are three distinct collinear points, then exactly one of $B * A * C$, $A * B * C$ and $A * C * B$ holds.
- (O4) (Pasch's axiom) Let $A$, $B$ and $C$ be not collinear, and let $\ell$ be a line in the plane through them that contains none of them. If $\ell$ contains a point $D$ with $A * D * B$, then $\ell$ contains a point $E$ with $A * E * C$ or $B * E * C$.

Let $m$ be a line. Then there are exactly two [strict total orders](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md) $<$ on the set of points of $m$ with the following property: for all points $A$, $B$ and $C$ of $m$,

$$A * B * C \quad \text{if and only if} \quad A < B < C \ \text{ or } \ C < B < A.$$

Each of these two orders is the reverse of the other one.

## Expansion

For a point $O$ of $m$ take another line through $O$, in a plane that contains $m$. By plane separation the points of $m$ other than $O$ form two classes, such that $O$ lies between two points if and only if they are in different classes. Both classes occur, since for $P \ne O$ on $m$ there is a point $Q$ with $P * O * Q$ by (O2). Fix two distinct points $U$ and $V$ of $m$. For each point $P$ of $m$ choose one of the two classes at $P$ and call it $R(P)$: for $P = U$ the class of $V$; for a point $P$ in the class of $V$ at $U$, the class at $P$ that does not contain $U$; for every other point $P$, the class at $P$ that contains $U$. Put $P < Q$ if $Q \in R(P)$. With (O3) one checks that for distinct $P$ and $Q$ exactly one of $P < Q$ and $Q < P$ holds. Then the choice of the classes gives the relation with betweenness, and transitivity follows from (O3). An order with the required property is determined by betweenness and by the order of $U$ and $V$, so there are at most two such orders, and the reverse of such an order is another one. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hartshorne's book and in Hilbert's book for the ordering of the points of a line, compare the statement with it, in particular whether it is stated for finitely many points only, and give the place.

## Depends on

- [Ordered geometry: the axioms of incidence and betweenness](axioms-of-incidence-and-betweenness.md)
- [Strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)

## Proof depends on

- [Plane separation in an ordered geometry](plane-separation.md)

## Sources

- R. Hartshorne, *Geometry: Euclid and Beyond*, Springer, 2000 (not read; unverified).
- D. Hilbert, *Grundlagen der Geometrie*, Teubner, 1899 (not read; unverified).
