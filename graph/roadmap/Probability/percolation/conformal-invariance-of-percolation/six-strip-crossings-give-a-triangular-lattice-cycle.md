# Six strip crossings give a triangular lattice cycle

Fix an integer $n\ge2$. Translate $R(8n,n)$ by the lattice vector
$(-4n-\lfloor n/2\rfloor,n)$ in integer coordinates. Take this rectangle
and its five rotations about the origin through multiples of $60^\circ$.
If each has a black crossing between its two short sides, the union of
the six paths contains a simple black cycle enclosing zero whose vertices
are at graph distances between $n$ and $3n$ from zero, inclusive.

The full rectangles need not lie in that annulus.

## Depends on

- [Row-end crossings of triangular lattice rectangles](row-end-crossings-of-triangular-lattice-rectangles.md)
- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)
- [Integer coordinates of triangular lattice sites](critical-site-percolation-and-exploration/site.md)
- [Embedding of the triangular lattice](critical-site-percolation-and-exploration/site-point.md)
- [Natural-valued floor and ceiling](../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [A walk in a simple graph](../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md)
- [Distance as the length of a shortest walk](../../../GraphTheory/paths-cycles-connectivity/extended-distance-between-vertices-of-a-simple-g/the-infimum-of-the-lengths-of-connecting-walks.md)
- [Cycles in a simple graph](../../../GraphTheory/paths-cycles-connectivity/extended-girth-of-a-simple-graph/the-minimum-length-of-a-cycle-or-infinity-if-non.md)
- [Closed segment in the plane](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/segment.md)
- [Simple polygons](../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)
- [Jordan curve theorem for polygons](../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md)

## Proof depends on

- [Unit triangles of the triangular lattice](../../../Combinatorics/tilings-board-placements/lozenge-tilings-of-hexagons/lattice-triangle.md)
- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [The even–odd point-in-polygon test](../../../ComputerScience/computational-geometry/polygons-and-triangulations/the-evenodd-point-in-polygon-test.md)

## Expansion

Use the cyclic list $u,u+v,v,-u,-u-v,-v$ of linear forms. Clip each
crossing to the outer hexagon. Neighbouring clipped paths cross their
common parallelogram in opposite directions. Compare the resulting
closed walk with the hexagon of radius $2n$ by counting intersections
with a generic ray modulo two.

## Sources

Derived in lattice coordinates by clipping the paths, not the rectangles, to the outer hexagon.
