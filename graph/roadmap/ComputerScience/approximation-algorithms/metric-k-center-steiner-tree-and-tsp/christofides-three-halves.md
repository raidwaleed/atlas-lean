# Christofides' 3/2-approximation for metric TSP

Let $V$ be a finite nonempty list of distinct vertices, and let $d$ be a cost function on ordered pairs of vertices, with values in $\mathbb{R}$ or, more generally, in a linearly ordered cancellative additive commutative monoid. Suppose that $d$ is symmetric, $d(x, y) = d(y, x)$, and satisfies the triangle inequality $d(x, z) \le d(x, y) + d(y, z)$, for all vertices $x$, $y$, $z$.

**Christofides' algorithm**, run on the complete graph on $V$ with costs $d$, takes

- a [minimum spanning tree](../double-tree-approximation-for-metric-tsp/is-min-spanning.md) $T$ of $V$;
- a [perfect matching](perfect-matching-on.md) $M$ of minimum [weight](weight.md) on the set of the vertices of odd degree in $T$;
- an Euler circuit of the multigraph $T \uplus M$ at a vertex of $V$: a closed walk that uses every edge of $T$ and every pair of $M$ exactly once, where a pair that is both an edge of $T$ and a pair of $M$ gives two parallel edges.

It then shortcuts repeated vertices: in the list of the vertices visited by the circuit, it keeps each vertex at its first occurrence only.

For every choice of $T$, $M$ and the circuit, the resulting list $\tau$ is a [tour](../double-tree-approximation-for-metric-tsp/is-tour.md) of $V$, that is, a list that contains each vertex of $V$ exactly once and no other vertex, and

$$
2\, d(\tau) \le 3\, d(H) \qquad \text{for every tour } H \text{ of } V.
$$

Here a tour $(x_0, \dots, x_k)$ has the [cost of a closed tour](../double-tree-approximation-for-metric-tsp/tour-cost.md), $\sum_{i=1}^{k} d(x_{i-1}, x_i) + d(x_k, x_0)$. For real costs, $\tau$ thus costs at most $\frac32$ times the cost of any tour of $V$, in particular of an optimal tour. If $V$ has at least three vertices, the tours of $V$, read cyclically, are the Hamiltonian cycles of the complete graph on $V$.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The algorithm can be carried out: the number of vertices of odd degree in $T$ is even by the [handshake lemma for edge-indexed multigraphs](../../../GraphTheory/paths-cycles-connectivity/eulerian-circuits/even-sum-degree.md), so these vertices have a perfect matching, and $T \uplus M$ is connected with all degrees even, so it has an Euler circuit by [Euler circuits in edge-indexed multigraphs](../../../GraphTheory/paths-cycles-connectivity/eulerian-circuits/exists-indexed-eulerian.md).

By symmetry and the triangle inequality, $d \ge 0$. If $V$ has one vertex, then $\tau$ is the only tour, and $2\, d(\tau) \le 3\, d(\tau)$. Otherwise no tree, matching or tour uses a cost $d(x, x)$, so these may be taken as $0$. Let $\mathrm{OPT}$ be the least cost of a tour. Then $d(T) \le \mathrm{OPT}$, since deleting an edge of an optimal tour gives a spanning tree ([A minimum spanning tree costs at most any tour](../double-tree-approximation-for-metric-tsp/weight-le-tour-cost.md)); $2\, d(M) \le \mathrm{OPT}$ by [Minimum perfect matchings on even vertex sets cost at most half a tour](tsp-perfect-matching-bound.md); the Euler circuit costs $d(T) + d(M)$, and shortcutting does not increase the cost.

## Sources

- N. Christofides, "Worst-Case Analysis of a New Heuristic for the Travelling Salesman Problem", technical report 388, Graduate School of Industrial Administration, Carnegie-Mellon University, 1976.
- D. P. Williamson and D. B. Shmoys, "The Design of Approximation Algorithms", Cambridge University Press, 2011.
