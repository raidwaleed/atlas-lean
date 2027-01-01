# Spectral gap of connected regular multigraphs with self-loops

Let $G$ be a $D$-regular multigraph on $N$ vertices, given by a [rotation map](../../../graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/rotation-map.md): every vertex has $D$ labels, and each label at $v$ stands for an edge from $v$ to some vertex. An edge at $v$ that leads back to $v$ is a self-loop, and edges at a vertex are counted by their labels. Suppose that $G$ is connected: any two vertices are joined by a walk. Let $\lambda(G)$ be its [spectral expansion](../../../graph-families-and-operations/expansion-and-mixing/expander-graph-operations/spectral-expansion.md).

(1) If at least half of the edges at every vertex are self-loops, then $\lambda(G) \le 1 - \frac{1}{2 N^2 D^2}$.

(2) If every vertex carries at least one self-loop, then $\lambda(G)^2 \le 1 - \frac{1}{D N^3}$, and $\lambda(G) \le 1 - \frac{1}{8 D N^3}$.

A fraction with denominator $0$ is read as $0$; this occurs only for $N = 0$ or $D = 0$.

## Remarks

The source's claims beyond the statement above. Reingold's algorithm for undirected connectivity in logarithmic space starts from an inverse-polynomial spectral gap of this kind.

## Proof sketch

If $N \le 1$, then $0$ is the only function with mean zero, so $\lambda(G) = 0$ and the bounds hold. Let $N \ge 2$; then $D \ge 1$, since $G$ is connected.

For (1), every nonempty set of at most half the vertices has a leaving edge, so the [edge expansion](../../../graph-families-and-operations/expansion-and-mixing/expander-graph-operations/edge-expansion.md) of $G$ is at least $1/N$. [Cheeger's inequality](../conductance-and-cheeger-s-inequality/exists-threshold-cut-le-sqrt.md) then bounds the [second eigenvalue](../../../graph-families-and-operations/expansion-and-mixing/expander-graph-operations/second-eigenvalue.md) by $\lambda_2(G) \le 1 - \frac{1}{2N^2D^2}$. In each row of the matrix of the [walk operator](../../../graph-families-and-operations/expansion-and-mixing/expander-graph-operations/walk-operator.md) $W_G$, which is symmetric, the diagonal entry is at least the sum of the other entries, which are nonnegative. So $W_G$ is positive semidefinite, and $\lambda(G) = \lambda_2(G)$, as for the [lazy graph](../../../graph-families-and-operations/expansion-and-mixing/expander-graph-operations/lazy-graph-spectral-bounds.md).

For (2), let $f$ be a function on the vertices with $\sum_v f(v) = 0$ and $\sum_v f(v)^2 = 1$. Its maximum and its minimum differ by at least $N^{-1/2}$. A path between vertices where they are attained has at most $N - 1$ edges, so some edge joins two vertices $v$ and $w$ with $\delta = |f(v) - f(w)| \ge N^{-3/2}$. By the self-loops, $f(v)$ and $f(w)$ are both among the values of $f$ at the ends of the $D$ edges at $v$, and also among those at $w$. For $D$ numbers, two of which differ by $\delta$, the mean of the squares exceeds the square of the mean by at least $\delta^2/(2D)$. Using this at $v$ and at $w$, and summing over all vertices,

$$
\sum_u (W_G f)(u)^2 \le \sum_u f(u)^2 - \frac{\delta^2}{D} \le 1 - \frac{1}{D N^3}.
$$

This gives the bound on $\lambda(G)^2$. The bound on $\lambda(G)$ follows, because $\sqrt{1 - t} \le 1 - t/2 \le 1 - t/8$ for $0 \le t \le 1$.

## Sources

- O. Reingold, "Undirected Connectivity in Log-Space", Journal of the ACM, 2008.
- S. Arora, B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
- S. Hoory, N. Linial, A. Wigderson, "Expander Graphs and Their Applications", Bulletin of the American Mathematical Society, 2006.
