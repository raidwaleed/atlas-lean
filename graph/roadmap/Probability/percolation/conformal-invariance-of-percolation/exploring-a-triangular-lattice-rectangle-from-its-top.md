# Exploring a triangular lattice rectangle from its top

In $R(a,n)$ with independent fair site colours, inspect all sites of the
top row, then repeatedly inspect an unexamined neighbour of a white site
already found, using a fixed order to break ties. Stop when there is
none. Let $W$ consist of the white sites found and $B$ of the black
sites found.

Conditional on any possible inspection record, all unexamined sites
still have independent fair colours. The following are equivalent:

1. The original rectangle has a horizontal black crossing.
2. $W$ misses the bottom row.
3. $B$ contains a horizontal crossing.

In particular a crossing, when present, can be selected from the record
alone.

## Depends on

- [Row-end crossings of triangular lattice rectangles](row-end-crossings-of-triangular-lattice-rectangles.md)
- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)
- [Bernoulli product measure on configuration space](../../random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)
- [Critical law on site colours](critical-site-percolation-and-exploration/critical-law.md)
- [A walk in a simple graph](../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Mass of a configuration under a finite Bernoulli product measure, real form](../../random-fields/bernoulli-product-measures-and-cylinder-events/real-singleton.md)
- [Probability of a finitely dependent event as a finite weight](../../random-fields/bernoulli-product-measures-and-cylinder-events/real-prob-cylinder-eq-prob.md)
- [Bernoulli product measure of an event on a finite index set](../../random-fields/bernoulli-product-measures-and-cylinder-events/finite-real-prob-eq-prob.md)
- [Coordinates of a product of probability spaces are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [I Indep bi Sup of pairwise disjoint](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [Unit triangles of the triangular lattice](../../../Combinatorics/tilings-board-placements/lozenge-tilings-of-hexagons/lattice-triangle.md)
- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)
- [Jordan curve theorem for polygons](../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md)
- [The board graph joins distinct vertices sharing a triangle](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/board-graph.md)
- [Interior and rim sites](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/site.md)
- [Boundary and interior colours](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/paint.md)
- [The rim edges form an alternating cycle](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/rim-edge.md)
- [Side occurrences distinguish boundary from interior edges](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/has-rim-incidence.md)
- [Every full coloring yields a monochromatic path between distinct arcs of one color](../../../GameTheory/not-yet-classified/part-02/alternating-boundary-hex/alternating-boundary-crossing.md): use four exterior vertices, one per side, with alternating colours.

## Expansion

Give every unexamined vertex the colour white. No new white path can
leave the explored white cluster, including when that cluster is empty.

## Related results

- [Schramm–Steif revealment bound for a Fourier level](../../correlation-inequalities/noise-sensitivity/schramm-steif-revealment-fourier-level-bound.md): the proof sketch uses the same observation about the unexamined coordinates of a finite input.

## Sources

Derived by exploring the white sites connected to the top and using the four-arc crossing alternative.
