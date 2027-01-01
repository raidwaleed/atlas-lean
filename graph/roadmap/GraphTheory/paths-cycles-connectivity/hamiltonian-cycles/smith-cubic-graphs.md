# Smith's theorem on Hamiltonian cycles of cubic graphs

Let $G$ be a finite simple graph in which every vertex has degree $3$. A *Hamiltonian cycle* of $G$ is here a subgraph of $G$ that is a cycle and contains all vertices of $G$; it has no starting point and no direction.

Then for every edge $e$ of $G$ the number of Hamiltonian cycles of $G$ that contain $e$ is even; it may be $0$.

## Expansion

Let $e = xy$. Consider all paths $P$ in $G$ that start with $x, y$ and visit every vertex exactly once. Let $z$ be the last vertex of such a path. Besides the vertex before it on $P$, the vertex $z$ has two neighbours. For each of these two neighbours $w$ with $w \ne x$ there is another such path: if $w^+$ is the vertex after $w$ on $P$, delete the edge $w w^+$ and add the edge $z w$, so that the new path ends in $w^+$. Call the two paths neighbours of each other; the same operation at $w$ leads from the new path back to $P$. In this way the paths are the vertices of a finite graph. In it the degree of $P$ is $2$ if $z$ is not adjacent to $x$, and $1$ if $z$ is adjacent to $x$. The paths of the second kind correspond one to one to the Hamiltonian cycles that contain $e$: add the edge $zx$, and conversely delete from the cycle the edge at $x$ that is different from $e$. Since the number of vertices of odd degree in a finite graph is even, the claim follows. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Tutte for the theorem on the number of Hamiltonian circuits through an edge of a cubic graph and for its attribution to Smith, compare the statement with it and give the place.

## Depends on

- [Cycles in a graph](../cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md), where a cycle has a base vertex and a direction

## Proof depends on

- [Handshake lemma for edge-indexed multigraphs](../eulerian-circuits/even-sum-degree.md)

## Related topics

- [Possible orders of finite simple cubic graphs](../../graph-families-and-operations/cubic-graph-orders/exists-cubic-iff.md)

## Sources

- W. T. Tutte, "On Hamiltonian circuits", *Journal of the London Mathematical Society* 21 (1946), 98–101 (not read; unverified).
- A. G. Thomason, "Hamiltonian cycles and uniquely edge colourable graphs", *Annals of Discrete Mathematics* 3 (1978), 259–268 (not read; unverified).
