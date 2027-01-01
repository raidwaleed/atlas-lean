# Greedy peeling for the densest subgraph

Let $G$ be a finite simple graph with vertex set $V$ and $n \ge 1$ vertices. The *density* of a nonempty set $W \subseteq V$ is $d(W) = e(W) / |W|$, where $e(W)$ is the number of edges of $G$ with both ends in $W$.

List the vertices of $G$ as $v_1, \dots, v_n$ such that, for every $i$, the vertex $v_i$ has the least degree in the subgraph induced on $V_i = \{v_i, v_{i+1}, \dots, v_n\}$; if several vertices have the least degree, any of them may be chosen. Then

$$
\max_{1 \le i \le n} d(V_i) \ge \frac12 \max_{\emptyset \ne W \subseteq V} d(W).
$$

## Expansion

Let $W$ be a nonempty set of the largest density $\rho$. Every vertex of $W$ has at least $\rho$ neighbours in $W$: this is clear if $W$ has only one vertex, since then $\rho = 0$, and otherwise the removal of a vertex with fewer neighbours in $W$ would give a set of larger density. Let $i$ be the least index with $v_i \in W$, so that $W \subseteq V_i$. Then $v_i$ has at least $\rho$ neighbours in $V_i$, and by the choice of $v_i$ every vertex of $V_i$ has at least as many neighbours in $V_i$ as $v_i$. So $V_i$ induces at least $\rho |V_i| / 2$ edges. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Charikar for the greedy algorithm for the densest subgraph of an undirected graph and its guarantee, compare the definition of the density and the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Degenerate graphs have degeneracy orderings](../../graph-coloring/part-01/degeneracy-and-greedy-coloring/exists-degeneracy-ordering.md)
- [Nash–Williams arboricity theorem](../../graph-invariants-and-labelings/nash-williams-arboricity-theorem/nash-williams-arboricity.md)

## Sources

- M. Charikar, "Greedy approximation algorithms for finding dense components in a graph", in *Approximation Algorithms for Combinatorial Optimization (APPROX 2000)*, Lecture Notes in Computer Science 1913, Springer, 2000, 84–95 (not read; unverified).
