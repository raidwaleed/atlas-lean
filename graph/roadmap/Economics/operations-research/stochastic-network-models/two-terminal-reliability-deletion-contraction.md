# Two-terminal reliability and its deletion–contraction recursion for independent edge failures

Let $G$ be a finite undirected graph, in which loops and parallel edges are allowed, and let $s$ and $t$ be vertices of $G$, possibly equal. Each edge $e$ works with probability $p_e \in [0, 1]$ and fails otherwise, independently of the other edges. The *two-terminal reliability* $R(G; s, t)$ is the probability that $G$ has a path from $s$ to $t$ all of whose edges work; the path without edges counts when $s = t$, so that $R(G; s, s) = 1$.

For an edge $e$ of $G$ let $G - e$ be the graph obtained by deleting $e$, and $G / e$ the graph obtained by deleting $e$ and then identifying its two ends; every other edge is kept, with its probability, even if it becomes a loop. Let $\bar{s}$ and $\bar{t}$ be the vertices of $G / e$ that come from $s$ and $t$. Then

$$R(G; s, t) = p_e \, R(G / e; \bar{s}, \bar{t}) + (1 - p_e) \, R(G - e; s, t).$$

If $G$ has no edges, then $R(G; s, t)$ is $1$ for $s = t$ and $0$ for $s \ne t$. So the recursion determines $R(G; s, t)$ by induction on the number of edges.

## Expansion

Fix the states of the other edges, average over the two states of $e$ with the weights $p_e$ and $1 - p_e$, and then average over the states of the other edges. If $e$ fails, the working paths are those of $G - e$. If $e$ works, then $s$ and $t$ are joined by working edges of $G$ exactly when $\bar{s}$ and $\bar{t}$ are joined by working edges of $G / e$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Colbourn's book for the factoring (deletion–contraction) formula for two-terminal reliability, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. J. Colbourn, *The Combinatorics of Network Reliability*, Oxford University Press, 1987 (not read; unverified).
