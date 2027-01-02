# Negative-weight single-source shortest paths with integer weights bounded below by -W

Let $G=(V,E,w)$ be a directed graph with $n=|V|$ vertices, $m=|E|\ge n$ edges and integer weights $w:E\to\mathbb{Z}$, and let $W\ge 2$ be an integer with $w(e)\ge -W$ for every $e\in E$. For $u,v\in V$ let $\mathrm{dist}_G(u,v)$ be the infimum of $w(P)$ over all directed $u$-$v$ walks $P$, with $\mathrm{dist}_G(u,v)=+\infty$ if $v$ is not reachable from $u$ and $\mathrm{dist}_G(u,v)=-\infty$ if some $u$-$v$ walk meets a cycle of negative total weight. The graph may have loops and parallel edges, the walk without edges counts as a walk from each vertex to itself, and a directed cycle is a closed walk with at least one edge whose edges start at pairwise distinct vertices.

The *negative-weight single-source shortest paths problem* (negative-weight SSSP) asks: given $G$ and a source $s\in V$, output either

1. a shortest-path tree, that is, a tree $T$ of edges of $G$, directed away from its root $s$, that contains every vertex reachable from $s$ and in which the path from $s$ to each such vertex $v$ has weight $\mathrm{dist}_G(s,v)$, or
2. a directed cycle $C$ of $G$ with $w(C)<0$.

See [Existence of a reachable negative cycle](../bellman-ford-algorithm/has-reachable-negative-cycle.md) for negative cycles that can be reached from the source, and [Negative cycles](../floyd-warshall-algorithm/is-negative-cycle.md) for negative cycles of a weight matrix.

## Remarks

For graphs without parallel edges, algorithms are analysed on the [word RAM](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md) with words of $\Theta(\log(nM))$ bits, where $M\ge 2$ bounds $|w(e)|$ for every $e\in E$ (the lower bound $W$ does not bound positive weights), so that every input weight and every sum of at most $n$ weights fits in $O(1)$ words. This is not part of the formal statement.

In this word-RAM model either certificate, the tree or the cycle, can be checked in $O(m)$ time. For a proposed tree, check its edges and rooted tree structure, then compute its path weights $d$ from $s$. Scan every edge $uv$ of $G$ with $u$ in the tree to check that $v$ is also in it and $d(v)\le d(u)+w(uv)$. Closure gives coverage, and summing the inequalities along a walk from $s$ proves optimality. Conversely, every shortest-path tree passes this check. If a cycle of negative weight can be reached from $s$, no tree passes it, since the inequalities along the cycle would give the cycle a nonnegative weight. For a proposed cycle, check that the listed edges are edges of $G$ and form a closed walk, that their starting vertices are distinct, and that the total weight is negative. Here $n\le m$, so the work for each vertex also fits in $O(m)$ time. Both $O(m)$ checks also work with parallel edges whenever the graph, the proposed certificate and a workspace of $O(n)$ words fit in the stated word-RAM address space, by identifying each certificate edge by its index in the input. With parallel edges too, every input weight and every sum of at most $n$ weights fits in $O(1)$ words. This is not part of the formal statement.

The source's claims beyond the statement above. The classical baselines are the [Bellman-Ford algorithm](../bellman-ford-algorithm/bellman-ford.md), running in $O(mn)$ time, and the scaling algorithms of Gabow, of Gabow and Tarjan, and of Goldberg, which led to running time $O(m\sqrt{n}\log W)$ for weights with $w(e) \ge -W$, $W \ge 2$ (Bernstein, Nanongkai and Wulff-Nilsen, Section 1, who cite the Gabow-Tarjan bound as $\tilde{O}(m\sqrt{n}\log W)$).

## Sources

- Aaron Bernstein, Danupon Nanongkai, Christian Wulff-Nilsen, "Negative-Weight Single-Source Shortest Paths in Near-linear Time", FOCS (2022), arXiv:2203.03456, abstract and Section 1 (Bellman-Ford and the scaling algorithms of Gabow, Gabow-Tarjan and Goldberg).
- Richard Bellman, "On a Routing Problem", Quarterly of Applied Mathematics 16(1) (1958).
- Harold N. Gabow, "Scaling Algorithms for Network Problems", Journal of Computer and System Sciences 31(2) (1985).
- Harold N. Gabow, Robert E. Tarjan, "Faster Scaling Algorithms for Network Problems", SIAM Journal on Computing 18(5) (1989).
- Andrew V. Goldberg, "Scaling Algorithms for the Shortest Paths Problem", SIAM Journal on Computing 24(3) (1995).
