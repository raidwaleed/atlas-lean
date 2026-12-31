# The expected cover time of a connected graph with $n$ vertices and $m$ edges is at most $2m(n-1)$

Let $G$ be a finite connected simple graph with $n \ge 1$ vertices and $m$ edges, and let $s$ be a vertex of $G$. The simple random walk from $s$ is the Markov chain $X_0 = s, X_1, X_2, \dots$ on the vertices of $G$ in which $X_{t+1}$ is a uniformly random neighbour of $X_t$; if $n = 1$, there is no neighbour, and the walk stays at $s$. Its cover time is

$$\tau = \min \{ t \ge 0 : \{X_0, \dots, X_t\} \text{ contains every vertex of } G \},$$

with $\tau = \infty$ if there is no such $t$. Then

$$\mathbb{E}[\tau] \le 2 m (n - 1).$$

## Remarks

[The mean first-entry time is bounded in tail-sum form](../eulerian-hitting-time/mean-bound.md) states the same bound for the expected time to reach one given vertex, for finite weakly connected directed multigraphs in which every vertex has equal and positive indegree and outdegree; a simple graph with $m$ edges has $2m$ darts.

## Expansion

For $n = 1$ the start already covers the graph, and $\tau = 0$. Let $n \ge 2$, so that $m \ge 1$. Consider the walk on the $2m$ directed edges, in which a step from $u$ to $v$ is followed by a step from $v$ to a random neighbour. Its stationary distribution is uniform, so the expected time from one passage through $(u, v)$ to the next is $2m$. In this time the walk goes from $v$ to $u$ and back to $v$, so for adjacent $u$ and $v$ the expected times from $u$ to $v$ and from $v$ to $u$ add up to at most $2m$. A closed walk from $s$ along a spanning tree uses each of the $n - 1$ tree edges once in each direction, and the sum of the expected times between its successive vertices bounds the expected cover time. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Aleliunas and others for the bound on the expected cover time, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Aleliunas, R. M. Karp, R. J. Lipton, L. Lovász and C. Rackoff, "Random walks, universal traversal sequences, and the complexity of maze problems", in *20th Annual Symposium on Foundations of Computer Science (FOCS 1979)*, 218–223 (not read; unverified).
