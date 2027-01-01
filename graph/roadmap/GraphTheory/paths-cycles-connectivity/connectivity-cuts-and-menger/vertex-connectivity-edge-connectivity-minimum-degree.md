# Vertex connectivity, edge connectivity and minimum degree

Let $G$ be a finite simple graph with vertex set $V$ and $n = |V| \ge 2$; it need not be connected.

- The *vertex connectivity* $\kappa(G)$ is the largest integer $k \ge 0$ for which $G$ is [$k$-vertex-connected](vertex-connectivity/is-vertex-connected.md), that is, $n > k$ and the graph stays connected after the deletion of any set of fewer than $k$ vertices. So $\kappa(G) = 0$ if $G$ is not connected, and $\kappa(G) = n - 1$ if $G$ is complete.
- The [*edge connectivity*](cartesian-edge-connectivity/edge-cut-number.md) $\lambda(G)$ is the smallest number of edges between $S$ and $V \setminus S$, over all sets $S \subseteq V$ that are neither empty nor equal to $V$.
- The *minimum degree* $\delta(G)$ is the smallest [degree](../../graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md) of a vertex.

Then

$$\kappa(G) \le \lambda(G) \le \delta(G).$$

## Expansion

For $S = \{v\}$ with a vertex $v$ of degree $\delta(G)$ there are $\delta(G)$ edges between $S$ and $V \setminus S$; this gives the second inequality. For the first one let $S$ be a nonempty proper subset of $V$ with exactly $\lambda(G)$ edges between $S$ and $V \setminus S$. If every vertex in $S$ is adjacent to every vertex outside $S$, then $\lambda(G) = |S| (n - |S|) \ge n - 1 \ge \kappa(G)$. Otherwise choose $x \in S$ and $y \in V \setminus S$ that are not adjacent. From each edge between $S$ and $V \setminus S$ choose one end: the end outside $S$ if $x$ is the other end, and the end in $S$ if $x$ is not an end. The set $C$ of chosen vertices has at most $\lambda(G)$ elements and contains neither $x$ nor $y$. After the deletion of $C$ no edge between $S$ and $V \setminus S$ is left, so $x$ and $y$ are not connected, and $\kappa(G) \le |C|$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Whitney's article and in Diestel's book for the inequalities between the three numbers, compare the statement with them, in particular the vertex connectivity of a complete graph, and give the places.

## Depends on

- [$k$-vertex-connected graph](vertex-connectivity/is-vertex-connected.md)
- [Edge connectivity of a finite graph](cartesian-edge-connectivity/edge-cut-number.md)
- [Degree at a vertex with finitely many neighbors](../../graphs-subgraphs-homomorphisms/the-degree-sum-formula/degree.md)

## Proof depends on

None.

## Related topics

- [Edge connectivity as a deletion threshold](cartesian-edge-connectivity/is-edge-connected-iff-le-edge-cut-number.md)

## Sources

- H. Whitney, "Congruent graphs and the connectivity of graphs", *American Journal of Mathematics* 54 (1932), 150–168 (not read; unverified).
- R. Diestel, *Graph Theory*, Springer (not read; unverified).
