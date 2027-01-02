# Doubling the width of a triangular lattice rectangle

Under independent fair site colours on the triangular lattice, the
row-end crossing probabilities satisfy, for integers $a\ge2$, $n\ge1$,

$$
p(2a,n)\ge\tfrac14 p(a,n)^2.
$$

## Depends on

- [Row-end crossings of triangular lattice rectangles](row-end-crossings-of-triangular-lattice-rectangles.md)
- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)
- [Critical law on site colours](critical-site-percolation-and-exploration/critical-law.md)
- [A walk in a simple graph](../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md)

## Proof depends on

- [Reflected crossings to the opposite bottom half](reflected-crossings-to-the-opposite-bottom-half.md): use the event and its reflection in the vertical midline.
- [Unit triangles of the triangular lattice](../../../Combinatorics/tilings-board-placements/lozenge-tilings-of-hexagons/lattice-triangle.md)
- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)
- [Jordan curve theorem for polygons](../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md)
- [Increasing event](../../correlation-inequalities/harris-fkg-bk/increasing-events-and-the-fkg-lattice-condition/is-increasing.md)
- [Intersection of two increasing events is increasing](../../correlation-inequalities/harris-fkg-bk/increasing-events-and-the-fkg-lattice-condition/inter.md)
- [Log-modularity of Bernoulli product weights](../../random-fields/bernoulli-product-measures-and-cylinder-events/real-singleton-log-modular.md)
- [FKG inequality for increasing events](../../correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality-events.md)
- [Harris inequality for finitely dependent increasing events](../../correlation-inequalities/harris-fkg-bk/harris-inequality/ih-harris-of-finite-depends-on.md)
- [Probability of a finitely dependent event as a finite weight](../../random-fields/bernoulli-product-measures-and-cylinder-events/real-prob-cylinder-eq-prob.md)
- [Bernoulli product measure of an event on a finite index set](../../random-fields/bernoulli-product-measures-and-cylinder-events/finite-real-prob-eq-prob.md)

## Expansion

If neither path has already crossed the whole board, their endpoints
alternate along its boundary, unless the two paths share an endpoint.
The events used for positive association require only the existence
of the paths, not a particular exploration record.

## Sources

For the reflection argument of Smirnov: G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, §5.5, Lemma 5.20 (not read; unverified). The row-end version here is derived using a top exploration.
