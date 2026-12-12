# Point location in a three-dimensional subdivision

A *three-dimensional subdivision* is a partition of $\mathbb{R}^3$ into finitely many pairwise disjoint objects of four kinds: *vertices*, which are points; *edges*, which are open line segments, open rays or lines; *facets*, which are relatively open polygonal regions of planes, bounded or not; and *cells*, which are open polyhedral regions of $\mathbb{R}^3$, bounded or not. One may also ask for point location only in a more restricted class of subdivisions, with this additional convention, which is chosen here and not taken from the sources: each facet is connected and open in its plane, each cell is connected and open in $\mathbb{R}^3$, and each of them is a finite union of regions cut out, in that plane or in space, by finitely many strict affine inequalities; and for every one of the objects $F$, the set $\overline{F} \setminus F$ is a union of objects of lower dimension. Under this convention an edge can end only at vertices, and a facet can border only on edges and vertices. The *faces* of the subdivision are the objects of all four kinds, and its *size* $n$ is its number of faces.

A *point-location query* takes a point $q \in \mathbb{R}^3$ and returns the face of the subdivision containing $q$. Since the faces are pairwise disjoint and cover $\mathbb{R}^3$, exactly one face contains $q$; a query point on the boundary of a cell is answered by the facet, edge or vertex that contains it, not by a cell.

## Related topics

- [Planar point location](../../point-location/README.md): the two-dimensional case.

## Sources

- J. Snoeyink, "Point location", Chapter 38 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017; preliminary version at <http://www.csun.edu/~ctoth/Handbook/chap38.pdf>: introduction (the point-location problem asks for the object containing a query point, among disjoint objects), Section 38.1 (the answer to a query is the name of the object containing it, the objects being points and the open intervals between them), the glossaries of Sections 38.1 (query time, usually a worst-case bound, and space, the memory used by the structure) and 38.2 (a planar subdivision partitions a region of the plane into point vertices, line-segment edges and polygonal faces), and Section 38.6 (subdivisions of three-space into polyhedra).
- [The Open Problems Project, problem 13](https://topp.openproblem.net/p13), source file `Problems/P.000013` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (subdivisions measured by their number of faces).
