# Russo–Seymour–Welsh bound for black cycles in annuli of the triangular lattice

**Theorem (Russo–Seymour–Welsh).** Consider [critical site percolation on the triangular lattice](critical-site-percolation-triangular-lattice.md) $\mathbb T=\mathbb Z+e^{i\pi/3}\mathbb Z$: each vertex is black with probability $1/2$ and white otherwise, independently, under the law $\mathbb P$. For $m\ge0$ let $\Lambda_m$ be the set of vertices at graph distance at most $m$ from $0$ in $\mathbb T$, and for $n\ge1$ let $A_n=\Lambda_{3n}\setminus\Lambda_{n-1}$. Let $O_n$ be the event that $A_n$ contains a cycle of $\mathbb T$, all of whose vertices are black, such that $0$ lies in the bounded component of the complement in $\mathbb R^2$ of the cycle drawn as a closed polygon. There is $\sigma>0$ such that $\mathbb P(O_n)>\sigma$ for every $n\ge1$. As $\mathbb P$ is unchanged when the two colours are exchanged, the same bound holds for white cycles.

## Depends on

- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)
- [Integer coordinates of triangular lattice sites](critical-site-percolation-and-exploration/site.md)
- [Embedding of the triangular lattice](critical-site-percolation-and-exploration/site-point.md)
- [Adjacency of sites](critical-site-percolation-and-exploration/face-adjacent.md)
- [Critical law on site colours](critical-site-percolation-and-exploration/critical-law.md)
- [Bernoulli product measure on configuration space](../../random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [A walk in a simple graph](../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md)
- [Distance as the length of a shortest walk](../../../GraphTheory/paths-cycles-connectivity/extended-distance-between-vertices-of-a-simple-g/the-infimum-of-the-lengths-of-connecting-walks.md)
- [Cycles in a simple graph](../../../GraphTheory/paths-cycles-connectivity/extended-girth-of-a-simple-graph/the-minimum-length-of-a-cycle-or-infinity-if-non.md)
- [Closed segment in the plane](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/segment.md)
- [Simple polygons](../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)
- [Jordan curve theorem for polygons](../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md)

## Proof depends on

- [FKG inequality for increasing events](../../correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality-events.md), for the crossings of six rectangles.
- [Row-end crossings of triangular lattice rectangles](row-end-crossings-of-triangular-lattice-rectangles.md)
- [A half-crossing bound from a triangular lattice rhombus](a-half-crossing-bound-from-a-triangular-lattice-rhombus.md): start at width $n$ for $n\ge2$.
- [Doubling the width of a triangular lattice rectangle](doubling-the-width-of-a-triangular-lattice-rectangle.md): double the width three times at fixed height.
- [Six strip crossings give a triangular lattice cycle](six-strip-crossings-give-a-triangular-lattice-cycle.md)
- [Probability of a finitely dependent event as a finite weight](../../random-fields/bernoulli-product-measures-and-cylinder-events/real-prob-cylinder-eq-prob.md)
- [Bernoulli product measure of an event on a finite index set](../../random-fields/bernoulli-product-measures-and-cylinder-events/finite-real-prob-eq-prob.md)
- [Mass of a configuration under a finite Bernoulli product measure, real form](../../random-fields/bernoulli-product-measures-and-cylinder-events/real-singleton.md)
- [Log-modularity of Bernoulli product weights](../../random-fields/bernoulli-product-measures-and-cylinder-events/real-singleton-log-modular.md)
- [Increasing event](../../correlation-inequalities/harris-fkg-bk/increasing-events-and-the-fkg-lattice-condition/is-increasing.md)
- [Intersection of two increasing events is increasing](../../correlation-inequalities/harris-fkg-bk/increasing-events-and-the-fkg-lattice-condition/inter.md)
- [Harris inequality for finitely dependent increasing events](../../correlation-inequalities/harris-fkg-bk/harris-inequality/ih-harris-of-finite-depends-on.md)
- [Exchange of site colours](critical-site-percolation-and-exploration/swap-colors.md)

## Remarks

The source's claims beyond the statement above. For an integer $a$ and an integer multiple $b$ of $\sqrt3/2$, let $H_{a,b}$ be the event that a black path crosses the subgraph induced by the vertices in $[0,a]\times[0,b]$ from left to right. The proof shows $\mathbb P(H_{2a,b})\ge\frac14\mathbb P(H_{a,b})^2$ (Lemma 5.20, by an argument of Smirnov) and $\mathbb P(H_{a,a\sqrt3})\ge\frac12$ (Lemma 5.22), so that $\mathbb P(H_{8n,n\sqrt3})$ is bounded below uniformly in $n$; six translated and rotated copies of that rectangle, each crossed lengthwise by a black path, give a black cycle in $A_n$ around $0$, and the FKG inequality bounds the probability of all six crossings from below (proof of Theorem 5.23, p. 107, and Figure 5.9, p. 108). The source also uses the bound for white cycles (proof of Lemma 5.40, p. 120).

## Expansion

Use the first and last site in every row as the two sides. For this
convention the rhombus, reflection and six-strip arguments give
an explicit bound. Put $b_0=1/2$ and $b_{j+1}=b_j^2/4$. For $n\ge2$ the
six increasing crossing events have joint probability at least $b_3^6$.
For $n=1$ take the six neighbours of zero to be black. Half the smaller
of $b_3^6$ and $2^{-6}$ gives a strict lower bound for each colour.

Compare the side convention and the top exploration with Lemmas 5.20
and 5.22, and the strip placement with Figure 5.9 at the locators below.

## Sources

- G. Grimmett, *Probability on Graphs: Random Processes on Graphs and Lattices*, 2nd edition, Cambridge University Press, 2018, author's copy at <https://www.statslab.cam.ac.uk/~grg1000/books/pgs2e-draft.pdf>, whose page numbers are used: §5.5, Lemmas 5.20 and 5.22 and Theorem 5.23 (pp. 105–107), stated for site percolation on the triangular lattice with density 1/2; the source credits the method to Russo and to Seymour and Welsh.
