# Row-end crossings of triangular lattice rectangles

Write a site as $(u,v)\in\mathbb Z^2$ at the point
$(u+v/2,\sqrt3\,v/2)$. Two sites are neighbours when their difference
is one of $\pm(1,0),\pm(0,1),\pm(1,-1)$.

For integers $a\ge2$ and $n\ge1$, let $R(a,n)$ be the graph induced by

$$
0\le v\le 2n,\qquad 0\le u+v/2\le a.
$$

The left and right sides consist of the first and last sites of each
row. Their horizontal coordinates are $0,a$ on even rows and
$1/2,a-1/2$ on odd rows. The bottom and top are the entire rows
$v=0$ and $v=2n$. Draw each edge as a straight segment.

A horizontal black crossing is a nearest-neighbour path of black sites
in this graph joining its left and right sides. Write $p(a,n)$ for its
probability under independent fair site colours.

## Depends on

- [Integer coordinates of triangular lattice sites](critical-site-percolation-and-exploration/site.md)
- [Embedding of the triangular lattice](critical-site-percolation-and-exploration/site-point.md)
- [Adjacency of sites](critical-site-percolation-and-exploration/face-adjacent.md)
- [Hex neighbours](../../../GameTheory/not-yet-classified/part-02/hex/adjacent.md)
- [A walk in a simple graph](../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md)
- [Closed segment in the plane](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/segment.md)
- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)
- [Critical law on site colours](critical-site-percolation-and-exploration/critical-law.md)
- [Bernoulli product measure on configuration space](../../random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

The sides are specified row by row to include the offset rows.
