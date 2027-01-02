# Linear-space logarithmic-time point location in three dimensions

Is there a data structure that, for every [three-dimensional subdivision](point-location-in-a-three-dimensional-subdivision.md) of size $n$ in the partition sense, without imposing the additional convention given there, uses $O(n)$ space and answers every point-location query in $O(\log n)$ time?

The space counts all storage, including any stored representation of the subdivision and not only the search index; the query time is the worst case over all query points $q \in \mathbb{R}^3$; and both are measured as functions of $n$. A query point on the boundary of a cell must be answered by the facet, edge or vertex containing it, as on the linked page. Like the source, the question fixes no model of computation.

## Depends on

- [Point location in a three-dimensional subdivision](point-location-in-a-three-dimensional-subdivision.md)

## Proof depends on

The question does not assume an answer.

## Remarks

TOPP 13 lists this question as open and reports $O(n \log n)$ space with $O(\log^2 n)$ query time (Statement, Status/Conjectures, Partial and Related Results). Snoeyink (§38.6) obtains these bounds for subdivisions of three-space into polyhedra by a plane sweep whose structures are made persistent by node-copying, and notes that the known methods in higher dimensions do not attain both linear space and logarithmic query time.

## Sources

- [The Open Problems Project, problem 13](https://topp.openproblem.net/p13), source file `Problems/P.000013` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- J. Snoeyink, "Point location", Chapter 38 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap38.pdf>: Section 38.6.
