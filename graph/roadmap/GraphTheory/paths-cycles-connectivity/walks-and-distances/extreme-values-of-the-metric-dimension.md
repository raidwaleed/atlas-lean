# Graphs of smallest and largest metric dimension

Let $G$ be a finite connected simple graph with $n \ge 2$ vertices, and let $d(u, v)$ be the [distance](../extended-distance-between-vertices-of-a-simple-g/the-infimum-of-the-lengths-of-connecting-walks.md) of two vertices, the number of edges of a shortest path. A set $S$ of vertices is *resolving* if for any two distinct vertices $u$ and $v$ there is a $w \in S$ with $d(u, w) \ne d(v, w)$. The *metric dimension* $\dim G$ is the smallest number of elements of a resolving set. Then

$$1 \le \dim G \le n - 1.$$

Moreover $\dim G = 1$ if and only if $G$ is a path, and $\dim G = n - 1$ if and only if $G$ is a complete graph.

## Expansion

The empty set is not resolving, as $n \ge 2$. The set of all vertices except one is resolving, since $d(w, w) = 0$ and $d(u, w) > 0$ for $u \ne w$. If $\{w\}$ is resolving, the $n$ distances from $w$ are different and at most $n - 1$, so each of the numbers $0, \dots, n-1$ occurs once. Adjacent vertices have distances from $w$ that differ by at most $1$, so $G$ is a path with $w$ as an end. Conversely, an end of a path forms a resolving set. In a complete graph a resolving set misses at most one vertex. If $G$ is not complete, there are vertices $x, y, z$ with $d(x, y) = 1$ and $d(x, z) = 2$, and the set of all vertices except $y$ and $z$ is resolving. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chartrand, Eroh, Johnson and Oellermann for the graphs with metric dimension $1$ and $n - 1$, compare the statement with it and give the place.

## Depends on

- [The infimum of the lengths of connecting walks](../extended-distance-between-vertices-of-a-simple-g/the-infimum-of-the-lengths-of-connecting-walks.md)

## Proof depends on

None.

## Related topics

- [Feasible instances of METRIC DIMENSION](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/graph-class-recognition-and-order-dimension/metric-dimension-feasible.md)
- [Resolving Set Locally Finite](../../graph-invariants-and-labelings/finite-neighbor-set-of-resolving.md)

## Sources

- F. Harary and R. A. Melter, "On the metric dimension of a graph", *Ars Combinatoria* 2 (1976), 191–195 (not read; unverified).
- G. Chartrand, L. Eroh, M. A. Johnson and O. R. Oellermann, "Resolvability in graphs and the metric dimension of a graph", *Discrete Applied Mathematics* 105 (2000), 99–113 (not read; unverified).
