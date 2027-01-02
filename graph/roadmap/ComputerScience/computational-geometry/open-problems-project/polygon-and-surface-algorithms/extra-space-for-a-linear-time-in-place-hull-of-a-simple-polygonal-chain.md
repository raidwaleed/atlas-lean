# Extra space for a linear-time in-place hull of a simple polygonal chain

**Question (TOPP 36).** How much extra space does a linear-time [in-place convex-hull algorithm for a simple polygonal
chain](in-place-convex-hull-of-a-simple-polygonal-chain.md) need: is $O(\log n)$ extra storage enough, or even $O(1)$?

**Published result.** For a closed simple chain (a simple polygon), Brönnimann and Chan give a linear-time algorithm using $O(1)$ extra space. For a general open simple chain, their linear-time construction uses $O(\log n)$ extra space. They suggest, without working out the details, that techniques from stable partition should reduce the open-chain bound to $O(1)$.

The open-chain construction (Sec. 3.2, p. 7) works with blocks of $s = 4\lceil\log_2 n\rceil$ points. The points at the two ends
of the list it maintains are held outside the array, in two small deques, one for each end. Each deque holds between $0$ and
$2s$ points at all times, so together they take at most $4s$ words, which accounts for the $O(\log n)$ extra space. In a
refinement described there, a single word holds all the pointers of the construction, and a lookup table lets them be handled
in $O(1)$ RAM operations.

## Depends on

- [In-place convex hull of a simple polygonal chain](in-place-convex-hull-of-a-simple-polygonal-chain.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The Open Problems Project marks the problem as solved (Status/Conjectures).
Brönnimann and Chan call their open-chain solution simple and self-contained, and name two cases with a very simple one
(Abstract). If the points inside the convex hull may be thrown away, so that the array need not remain a permutation of the
input, a single call to stable partition is enough. If the chain is closed, no stable partition is needed at all.

## Sources

- [The Open Problems Project, problem 36](https://topp.openproblem.net/p36), source file `Problems/P.000036` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures and Partial and Related Results.
- H. Brönnimann and T. M. Chan, "Space-efficient algorithms for computing the convex hull of a simple polygonal line in linear time", *Computational Geometry* 34(2) (2006), 75–82, <https://doi.org/10.1016/j.comgeo.2005.11.005>, and its conference version in *Proceedings of the 6th Latin American Symposium on Theoretical Informatics (LATIN 2004)*, Lecture Notes in Computer Science 2976, 162–171. The sections and page numbers are those of the authors' version at <https://tmc.web.engr.illinois.edu/deque_latin.pdf>, which was read: Abstract, Sec. 2.2 for closed chains and Sec. 3.2 for the open-chain construction and suggested refinement.
