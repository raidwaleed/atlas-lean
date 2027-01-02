# The pebbling number of a finite connected graph

Let $G$ be a connected simple graph with $n \ge 1$ vertices, $n$ finite, and let $D$ be its diameter, the largest distance between two vertices, where the distance is the number of edges of a shortest path. A distribution of $m$ pebbles puts $m$ pebbles in all on the vertices of $G$, any number of them on one vertex. A *pebbling step* removes two pebbles from a vertex and puts one pebble on an adjacent vertex. The *pebbling number* $\pi(G)$ is the least $m \ge 0$ such that, for every distribution of $m$ pebbles and every vertex $r$, some finite sequence of pebbling steps, possibly empty, leads to a distribution with at least one pebble on $r$.

This number exists, and

$$\max(n, 2^D) \le \pi(G) \le (2^D - 1)(n - 1) + 1.$$

## Expansion

For the upper bound let $(2^D - 1)(n - 1) + 1$ pebbles be distributed, and let $r$ be a vertex without a pebble. Then one of the other $n - 1$ vertices has at least $2^D$ pebbles. Its distance $d$ from $r$ is at most $D$, and $2^d$ of its pebbles can be moved along a shortest path to $r$, where their number is halved with every edge, so that one pebble arrives. For the lower bounds let $r$ be a vertex. Put one pebble on each vertex other than $r$ and none on $r$. No step is possible, so $n - 1$ pebbles are not always enough. Now choose $r$ and a vertex $v$ at distance $D$ from it, and put $2^D - 1$ pebbles on $v$. Give a pebble at distance $d$ from $r$ the weight $2^{-d}$. No pebbling step increases the sum of the weights. At the start the sum is less than $1$, so no pebble ever reaches $r$. In both cases fewer pebbles do not suffice either. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chung for the pebbling number and its simple bounds, compare the definition and the statement with it and give the place.

## Depends on

- [Lagarias–Saks pebbling step](../../../Combinatorics/additive-combinatorics/zero-sum-subset-sums/zero-sum-subsequences-of-small-cross-number/pebbling-step.md), with the cost 2 on every edge
- [Solvable pebbling configurations](../../../Combinatorics/additive-combinatorics/zero-sum-subset-sums/zero-sum-subsequences-of-small-cross-number/pebbling-solvable.md)

## Proof depends on

None.

## Related topics

- [Pebbling threshold bounds for the cubes (Czygrinow–Wagner, Alon)](../../../Combinatorics/additive-combinatorics/zero-sum-subset-sums/zero-sum-subsequences-of-small-cross-number/cube-pebbling-threshold-bounds.md)

## Sources

- F. R. K. Chung, "Pebbling in hypercubes", *SIAM Journal on Discrete Mathematics* 2 (1989), 467–472 (not read; unverified).
