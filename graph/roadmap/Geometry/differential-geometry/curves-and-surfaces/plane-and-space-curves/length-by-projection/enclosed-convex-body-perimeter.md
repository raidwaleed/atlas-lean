# Perimeter of a convex body inside a Jordan region

Let $K$ be a compact convex subset of the plane with nonempty interior. Suppose $K\subseteq F$, where $F$ consists of a simple closed curve and the bounded component of its complement, and a simple closed curve is the image of a continuous injective map from the unit circle. Then $\operatorname{per}(K)\le \operatorname{per}(F)$. For each region the perimeter is the length of a once-around traversal of its boundary, defined as the supremum, possibly infinite, of the sums of successive Euclidean distances over finite partitions of the traversal interval.

## Expansion

Compare $K$ with inscribed polygons. Take finitely many successive points of a traversal of the boundary of $K$. If they lie on one line, add a boundary point off this line; this does not decrease the sum of the distances. The segments between successive points then form the boundary of a convex polygon $P\subseteq K\subseteq F$. So the sum is the perimeter of $P$, which is at most $\operatorname{per}(F)$ by the estimate for polygons. The supremum of these sums is $\operatorname{per}(K)$.

## Depends on

- [Convex set](../../../../convex-geometry/convex-set.md)

## Proof depends on

- [Perimeter of a convex polygon inside a Jordan region](enclosed-convex-polygon-perimeter.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, *What is differential geometry?: curves and surfaces*, arXiv:2012.11814v7 (2025), §2E, Proposition 2.13 and its reduction to Lemma 2.14, pp. 20–21.
