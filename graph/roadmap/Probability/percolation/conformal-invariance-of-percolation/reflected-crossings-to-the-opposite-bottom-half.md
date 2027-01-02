# Reflected crossings to the opposite bottom half

Use independent fair site colours on $R(2a,n)$ for integers $a\ge2$,
$n\ge1$. Let $E$ be the event of a black path from the left side to
either the right side or the part of the bottom row with horizontal
coordinate at least $a$. Then

$$
\mathbb P(E)\ge\tfrac12 p(a,n).
$$

In fact, given any possible record of the top exploration in the left
$R(a,n)$ that contains a black horizontal crossing, the conditional
probability of $E$ is at least $1/2$.

## Depends on

- [Row-end crossings of triangular lattice rectangles](row-end-crossings-of-triangular-lattice-rectangles.md)
- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)
- [Critical law on site colours](critical-site-percolation-and-exploration/critical-law.md)
- [A walk in a simple graph](../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Exploring a triangular lattice rectangle from its top](exploring-a-triangular-lattice-rectangle-from-its-top.md)

## Proof depends on

- [Unit triangles of the triangular lattice](../../../Combinatorics/tilings-board-placements/lozenge-tilings-of-hexagons/lattice-triangle.md)
- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)
- [Simple polygons](../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)
- [Jordan curve theorem for polygons](../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md)
- [The board graph joins distinct vertices sharing a triangle](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/board-graph.md)
- [Interior and rim sites](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/site.md)
- [The rim edges form an alternating cycle](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/rim-edge.md)
- [Boundary and interior colours](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/paint.md)
- [Side occurrences distinguish boundary from interior edges](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/has-rim-incidence.md)
- [Every full coloring yields a monochromatic path between distinct arcs of one color](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/alternating-boundary-crossing.md): the two halves of the reflected upper boundary face two single-vertex lower arcs.
- [Exchange of site colours](critical-site-percolation-and-exploration/swap-colors.md)
- [Bernoulli product measure on configuration space](../../random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)
- [Probability of a finitely dependent event as a finite weight](../../random-fields/bernoulli-product-measures-and-cylinder-events/real-prob-cylinder-eq-prob.md)
- [Bernoulli product measure of an event on a finite index set](../../random-fields/bernoulli-product-measures-and-cylinder-events/finite-real-prob-eq-prob.md)
- [I Indep bi Sup of pairwise disjoint](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [Increasing event](../../correlation-inequalities/harris-fkg-bk/increasing-events-and-the-fkg-lattice-condition/is-increasing.md)
- [Finite additivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)

## Expansion

Trim the selected black crossing to avoid intermediate side contacts.
Join it to its reflected copy, across one edge if its last row is odd.
Use a fair auxiliary colour at a shared vertex on the reflection axis.
Only the original half of the upper boundary needs to be black in the
actual configuration.

## Sources

Derived by reflecting an explored crossing and applying the four-arc crossing alternative below it.
