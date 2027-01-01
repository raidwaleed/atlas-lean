# Perimeter of a convex polygon inside a Jordan region

Let $F$ be the union of a planar simple closed curve $J$ and the bounded component of its complement, where $J$ is the image of a continuous injective map from the unit circle. Let $P\subseteq F$ be a compact convex polygonal region with nonempty interior; its boundary consists of finitely many straight sides. The sum of the lengths of those sides is at most the length of $J$. The length of $J$ is the supremum, over finite partitions of a parameter interval for a once-around traversal, of the sums of Euclidean distances between successive points; it may be infinite.

## Expansion

First suppose that $P$ does not meet $J$. Cut $F$ along the sides of $P$, one after another. At each step the open side lies in the interior of the region that is left, because $P$ touches the boundary of this region only along the sides already used. Extend the side in both directions until it meets this boundary. This gives a chord, so the estimate for a single chord cut applies, and we keep the part that contains $P$. After the last cut all sides of $P$ lie on the boundary of the region that is left. This boundary is a simple closed curve, so it is the boundary of $P$, and the estimate follows.

If $P$ meets $J$, shrink $P$ slightly towards one of its interior points. The smaller copies lie in the interior of $F$, so the first case applies to them, and their perimeters tend to that of $P$.

## Depends on

- [Convex set](../../../../convex-geometry/convex-set.md)

## Proof depends on

- [A chord cut cannot increase perimeter](chord-cut-perimeter.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, *What is differential geometry?: curves and surfaces*, arXiv:2012.11814v7 (2025), §2E, Lemma 2.14 and its proof, pp. 20–21.
