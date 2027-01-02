# In-place convex hull of a simple polygonal chain

Let $A[1..n]$ be an array holding the $n \ge 3$ vertices of a simple polygonal chain, not all on one line, in order along the
chain. The chain is either open, that is, a [simple](../../../../GraphTheory/planar-graphs-and-minors/polygonal-drawing/is-simple.md)
[polygonal line](../../../../GraphTheory/planar-graphs-and-minors/polygonal-drawing/polygonal-line.md) whose knots are the
vertices, or closed, that is, a [simple polygon](../../polygons-and-triangulations/simple-polygons.md). An *in-place*
convex-hull algorithm for $A$ rearranges the points within $A$, so that the resulting array is a permutation of the input, and
outputs a number $h$ such that $A[1], \dots, A[h]$ are the vertices of the
[convex hull](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md) of the points, in order along its
boundary, in either direction. Its *extra space* is the number of memory words it uses beyond the array $A$, where a word holds
one point or an index into $A$; the array itself is not charged.

For an open chain with two vertices, or more generally with all vertices collinear, extend the same output convention to a
segment: the two extreme points must occupy $A[1]$ and $A[2]$ in either order, and the output is $h=2$.

## Depends on

- [Convex hull of a finite planar point set](../../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)
- [Polygonal line](../../../../GraphTheory/planar-graphs-and-minors/polygonal-drawing/polygonal-line.md)
- [Is Simple](../../../../GraphTheory/planar-graphs-and-minors/polygonal-drawing/is-simple.md)

## Sources

- [The Open Problems Project, problem 36](https://topp.openproblem.net/p36), source file `Problems/P.000036` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (the input in chain order, the rearrangement within the array, the output $h$ with the hull points first and in order, and the aim of keeping the storage beyond $A$ as small as possible).
- H. Brönnimann and T. M. Chan, "Space-efficient algorithms for computing the convex hull of a simple polygonal line in linear time", *Computational Geometry* 34(2) (2006), 75–82, <https://doi.org/10.1016/j.comgeo.2005.11.005>, and its conference version in *Proceedings of the 6th Latin American Symposium on Theoretical Informatics (LATIN 2004)*, Lecture Notes in Computer Science 2976, 162–171, as listed in the bibliography of the Open Problems Project entry. The page numbers below are those of the authors' version at <https://tmc.web.engr.illinois.edu/deque_latin.pdf>, which was read: Sec. 1, pp. 1–2 (an algorithm counts as space-efficient if, apart from the room its input takes, it uses hardly any memory or none; an in-place hull algorithm for a point set returns only the input array in a new order and the number of hull points), Sec. 2.2, p. 5 (the closed-chain algorithm leaves the input permuted in $A$ and returns an index $h$ for which $A[1], \dots, A[h]$ make up a convex polygon), and Sec. 3.2, p. 7 (the unit of extra space: the $O(\log n)$ extra space of the open-chain algorithm consists of two small deques that hold points of the chain).
