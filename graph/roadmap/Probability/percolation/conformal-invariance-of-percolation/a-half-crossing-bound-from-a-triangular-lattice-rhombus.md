# A half-crossing bound from a triangular lattice rhombus

In independent fair site percolation on the triangular lattice, for
all integers $n\ge2$ the row-end crossing probability satisfies

$$
p(n,n)\ge\tfrac12.
$$

In the rhombus $-n\le u\le n$, $0\le v\le2n$, exactly one of a black
crossing between the two constant-$u$ sides and a white crossing
between the two constant-$v$ sides occurs. Each alternative has
probability $1/2$.

## Depends on

- [Row-end crossings of triangular lattice rectangles](row-end-crossings-of-triangular-lattice-rectangles.md)
- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)
- [Critical law on site colours](critical-site-percolation-and-exploration/critical-law.md)
- [A walk in a simple graph](../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md)
- [Embedding of the triangular lattice](critical-site-percolation-and-exploration/site-point.md)

## Proof depends on

- [Hex neighbours](../../../GameTheory/not-yet-classified/part-02/hex/adjacent.md)
- [A filled Hex board has a crossing](../../../GameTheory/not-yet-classified/part-02/hex/filled-board-has-crossing.md)
- [Unit triangles of the triangular lattice](../../../Combinatorics/tilings-board-placements/lozenge-tilings-of-hexagons/lattice-triangle.md)
- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)
- [Jordan curve theorem for polygons](../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md)
- [Exchange of site colours](critical-site-percolation-and-exploration/swap-colors.md)
- [Probability of a finitely dependent event as a finite weight](../../random-fields/bernoulli-product-measures-and-cylinder-events/real-prob-cylinder-eq-prob.md)
- [Bernoulli product measure of an event on a finite index set](../../random-fields/bernoulli-product-measures-and-cylinder-events/finite-real-prob-eq-prob.md)

## Expansion

Exchange the two coordinates after translating the rhombus to a square
of integer indices. Cut the black crossing down to the strip between
horizontal coordinates zero and $n$, allowing a half-step at the sides.

## Sources

Derived by restricting the Hex crossing to a strip. The row-end convention is explicit here.
