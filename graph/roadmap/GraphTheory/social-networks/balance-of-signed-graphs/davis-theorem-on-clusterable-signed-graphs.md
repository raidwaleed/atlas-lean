# Davis's theorem on clusterable signed graphs

Let $G$ be a simple graph on a set $V$, finite or infinite, and let each edge of $G$ have a sign, positive or negative. The signed graph is *clusterable* if there is a partition of $V$ into nonempty sets, the clusters, such that the two endpoints of every positive edge lie in the same cluster and the two endpoints of every negative edge lie in different clusters. The number of clusters is not restricted; it can be one, and it can be infinite.

A cycle of $G$ consists of $k \ge 3$ different vertices $v_1, \dots, v_k$ and the $k$ edges $v_1 v_2, \dots, v_{k-1} v_k, v_k v_1$ of $G$.

The signed graph is clusterable if and only if no cycle of $G$ has exactly one negative edge.

## Expansion

If a cycle has exactly one negative edge, its other edges are positive and put all its vertices into one cluster, although the negative edge needs two. Conversely, take as clusters the connected components of the graph that has the vertex set $V$ and only the positive edges. Positive edges then lie within clusters. A negative edge within a cluster would have its endpoints joined by a path of positive edges, and would close this path to a cycle with exactly one negative edge. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Davis for the theorem on clusterable signed graphs, compare the statement with it, for graphs that are not complete and for infinite graphs as well, and give the place.

## Depends on

- [An irreflexive symmetric relation](../../graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md)

## Proof depends on

- [A walk in a simple graph](../../paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md)
- [Vertices of the path extracted from a walk](../../paths-cycles-connectivity/walks-and-distances/walks-and-paths/vertices-of-the-path-extracted-from-a-walk.md)

## Sources

- J. A. Davis, *Clustering and structural balance in graphs*, Human Relations 20 (1967), 181–187 (not read; unverified).
