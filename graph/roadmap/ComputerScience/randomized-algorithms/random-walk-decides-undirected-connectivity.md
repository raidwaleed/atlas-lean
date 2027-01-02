# A random walk of $4m(n-1)$ steps decides undirected connectivity with one-sided error

Let $G$ be a finite simple graph with $n \ge 1$ vertices and $m$ edges, and let $s$ and $t$ be two vertices of $G$, possibly equal. Start at $s$ and make $4m(n-1)$ steps. Each step goes to a uniformly random neighbour of the current vertex, and stays at the current vertex if it has no neighbour; given the current vertex, the choice is independent of the earlier ones. Accept if the walk is at $t$ at the start or after some step, and reject otherwise.

- If $G$ has no path from $s$ to $t$, the algorithm never accepts.
- If $G$ has a path from $s$ to $t$, the algorithm accepts with probability at least $1/2$.

So $k$ independent runs all reject with probability at most $2^{-k}$ if $G$ has a path from $s$ to $t$.

## Remarks

[Undirected connectivity is in randomized logarithmic space](../../TheoryOfComputation/randomized-and-quantum-complexity/randomized-computation/ustcon-mem-rl.md) states a decision in logarithmic work space and polynomial time, with acceptance probability at least $2/3$ for connected pairs.

## Expansion

The walk stays in the connected component of $s$, so it never reaches $t$ if there is no path. If $s = t$, the walk accepts at the start. If $s \ne t$ and there is a path, then $m \ge 1$ and $n \ge 2$, the component has at most $n$ vertices and at most $m$ edges, so its expected cover time is at most $2m(n-1)$, and by Markov's inequality the walk visits every vertex of the component, $t$ included, within $4m(n-1)$ steps with probability at least $1/2$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Aleliunas and others for the random walk algorithm for undirected connectivity, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [The expected cover time of a connected graph with $n$ vertices and $m$ edges is at most $2m(n-1)$](../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/cover-times-of-random-walks-on-graphs/cover-time-of-a-connected-graph.md)

## Sources

- R. Aleliunas, R. M. Karp, R. J. Lipton, L. Lovász and C. Rackoff, "Random walks, universal traversal sequences, and the complexity of maze problems", in *20th Annual Symposium on Foundations of Computer Science (FOCS 1979)*, 218–223 (not read; unverified).
