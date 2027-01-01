# The Erdős–Goodman–Pósa bound on the intersection number

A simple graph $G$ with vertex set $V$ is the [intersection graph](../../graph-coloring/chi-boundedness-and-hereditary-graph-classes/clique-free-segment-intersection-graphs-that-are/intersection-graph.md) of sets $S(v)$, one for each $v \in V$, if any two different vertices $v$ and $w$ are adjacent exactly when $S(v) \cap S(w) \ne \emptyset$. The sets may be empty, and they may be equal for different vertices. Every simple graph, finite or infinite, is the intersection graph of some sets: let $S(v)$ be the set of the edges of $G$ with the end $v$; the sets for two different vertices meet exactly when the vertices are adjacent.

Let $n \ge 0$ be an integer. Every simple graph with $n$ vertices is the intersection graph of subsets of a set with $\lfloor n^2/4 \rfloor$ elements. For every $n$ there is a simple graph with $n$ vertices that is not the intersection graph of subsets of any set with fewer elements.

## Expansion

If cliques $C_1, \dots, C_m$ of $G$ are such that both ends of every edge lie in one of them, then $G$ is the intersection graph of the sets $S(v) = \{i : v \in C_i\}$. So for the first claim it is enough to find at most $\lfloor n^2/4 \rfloor$ such cliques, and this is done by induction on $n$. If $G$ has no edge, no clique is needed. Otherwise let $u$ and $v$ be adjacent vertices. The graph without $u$ and $v$ needs at most $\lfloor (n-2)^2/4 \rfloor$ cliques. Add the clique $\{u, v\}$ and, for every other vertex $w$ that is adjacent to $u$ or to $v$, the clique that consists of $w$ and its neighbours among $u$ and $v$. These are at most $n - 1$ further cliques, and $\lfloor (n-2)^2/4 \rfloor + n - 1 = \lfloor n^2/4 \rfloor$. For the second claim take the complete bipartite graph with parts of $\lfloor n/2 \rfloor$ and $\lceil n/2 \rceil$ vertices, which has $\lfloor n^2/4 \rfloor$ edges. If it is the intersection graph of some sets, each element of their union lies in at most two of the sets, because the vertices whose sets contain it are pairwise adjacent. So different edges need different elements. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Erdős, Goodman and Pósa for the representation of a graph by set intersections, compare the statement with it, in particular whether the sets are required to be different or not empty, and give the place.

## Depends on

- [Intersection Graph](../../graph-coloring/chi-boundedness-and-hereditary-graph-classes/clique-free-segment-intersection-graphs-that-are/intersection-graph.md), for the definition

## Proof depends on

None.

## Related topics

- [Feasible COVERING BY CLIQUES instances](../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/covering-by-cliques-feasible.md), for the decision problem on coverings of the edges by cliques

## Sources

- P. Erdős, A. W. Goodman and L. Pósa, *The representation of a graph by set intersections*, Canadian Journal of Mathematics 18 (1966), 106–112, doi:10.4153/CJM-1966-014-3 (not read; unverified).
