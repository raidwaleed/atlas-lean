# Degree sequences of multigraphs without loops

Let $V$ be a finite set, and let $d(v) \ge 0$ be an integer for every $v \in V$. A *multigraph without loops* on $V$ consists of a finite set of edges and, for each edge, a set of two distinct elements of $V$, its ends; different edges may have the same ends. The *degree* of $v \in V$ is the number of edges that have $v$ as an end.

There is a multigraph without loops on $V$ in which every $v \in V$ has degree $d(v)$ if and only if the sum $\sum_{v \in V} d(v)$ is even and

$$d(v) \le \sum_{w \in V \setminus \{v\}} d(w) \qquad \text{for every } v \in V.$$

## Expansion

The sum of the degrees is twice the number of edges, and each edge at $v$ has its other end in $V \setminus \{v\}$; so the conditions are necessary. For the converse use induction on the sum. If it is zero, take no edges. Otherwise let $v$ be a vertex for which $d(v)$ is largest and $w$ one for which $d(w)$ is largest among the other vertices. By the second condition there is such a $w$, and $d(w) > 0$. Lower $d(v)$ and $d(w)$ by $1$. One checks that both conditions still hold, so there is a multigraph for the new numbers; add to it an edge with ends $v$ and $w$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hakimi's article for the condition on the largest degree of a graph with parallel edges, compare the statement with it, in particular whether loops are excluded, and give the place.

## Depends on

- [Edge-indexed multigraph](../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md)
- [Degree in an edge-indexed multigraph](../../paths-cycles-connectivity/eulerian-circuits/degree.md)

## Proof depends on

None.

## Related topics

- [Erdős–Gallai theorem](../erdos-gallai.md), for simple graphs

## Sources

- S. L. Hakimi, "On realizability of a set of integers as degrees of the vertices of a linear graph. I", *Journal of the Society for Industrial and Applied Mathematics* 10 (1962), 496–506 (not read; unverified).
