# Word count of a compressed-sparse-row graph encoding

Let a directed multigraph have the integers $0 \le u < n$ as vertices, where $n$ is a natural number. For each $u$, let $G_u$ be its ordered list of outgoing arcs, each given by a target vertex and a natural weight (possibly zero). Count every occurrence, including repeated pairs, in the total $m=\sum_{0 \le u < n}|G_u|$.

The [compressed-sparse-row encoding](compressed-sparse-row-graph-encoding.md) has exactly

$$
n+2+2m
$$

words. In particular, even the graph with no vertices has two words: the vertex count and the sole offset.

See also [scanning one compressed sparse row on the word RAM](compressed-sparse-row-scan.md).

## Sources

- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed., MIT Press, 2009 (not read; unverified).
- R. E. Tarjan, *Data Structures and Network Algorithms*, SIAM, 1983 (not read; unverified).
