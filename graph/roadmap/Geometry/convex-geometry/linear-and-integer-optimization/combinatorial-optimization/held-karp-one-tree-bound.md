# Held–Karp one-tree bound and the subtour relaxation of the travelling salesman problem

Let $V$ be a finite set with $n \ge 3$ elements, let $E$ be the set of the edges of the complete graph on $V$, that is, of the two-element subsets of $V$, and let $c \in \mathbb{R}^E$; the costs may be negative and need not satisfy the triangle inequality. For $S \subseteq V$ let $\delta(S)$ be the set of the edges with exactly one end in $S$, write $\delta(v) = \delta(\{v\})$, and for $x \in \mathbb{R}^E$ and $F \subseteq E$ let $x(F) = \sum_{e \in F} x_e$.

Fix a vertex $r \in V$. A one-tree is a set $T \subseteq E$ that consists of the edges of a spanning tree of the complete graph on $V \setminus \{r\}$ and of two different edges that contain $r$. Let $d_T(v)$ be the number of the edges of $T$ that contain $v$. For $\lambda \in \mathbb{R}^V$ put

$$
L(\lambda) = \min_T \Bigl( \sum_{e \in T} c_e + \sum_{v \in V} \lambda_v\, (d_T(v) - 2) \Bigr),
$$

where $T$ runs through the one-trees. Then the maximum of $L$ over $\mathbb{R}^V$ exists, and

$$
\max_{\lambda \in \mathbb{R}^V} L(\lambda) = \min \Bigl\{ \sum_{e \in E} c_e x_e : x \in \mathbb{R}^E,\ x \ge 0,\ x(\delta(v)) = 2 \text{ for all } v \in V,\ x(\delta(S)) \ge 2 \text{ for all } \emptyset \ne S \subsetneq V \Bigr\}.
$$

In particular, the left side does not depend on the choice of $r$.

## Expansion

By linear programming duality the maximum of $L$ is the minimum of $\sum_e c_e x_e$ over the points $x$ of the convex hull of the incidence vectors of the one-trees that satisfy $x(\delta(v)) = 2$ for all $v$; such points exist, since the edge set of every Hamiltonian cycle is a one-tree. By Edmonds' description of the spanning tree polytope, and because the convex hull of the incidence vectors of the two-element subsets of a finite set consists of the vectors with entries in $[0, 1]$ and sum $2$, this convex hull consists of the $x \ge 0$ with $x(\delta(r)) = 2$, $x_e \le 1$ for the edges $e$ that contain $r$, $x(E(V \setminus \{r\})) = n - 2$, and $x(E(S)) \le |S| - 1$ for the nonempty proper subsets $S$ of $V \setminus \{r\}$, where $E(S)$ is the set of the edges with both ends in $S$. If $x(\delta(v)) = 2$ for all $v$, then $2 x(E(S)) + x(\delta(S)) = 2 |S|$, so $x(E(S)) \le |S| - 1$ holds exactly when $x(\delta(S)) \ge 2$. For $S = \{r, u\}$, which is not $V$ because $n \ge 3$, this gives $x_e \le 1$ for $e = \{r, u\}$. Since $\delta(S) = \delta(V \setminus S)$, the two sets of points $x$ are the same. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Held and Karp for the bound by one-trees and its linear program, compare the statement with it and give the place.

## Depends on

- [Subtour elimination LP of a metric TSP instance](../../../../ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/subtour-elimination-lp.md), for the linear program on the right side in the metric case

## Proof depends on

- [Spanning tree polytope of a connected graph](../../../../ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/spanning-tree-polytope.md)
- [Strong linear programming duality](../linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- M. Held and R. M. Karp, "The traveling-salesman problem and minimum spanning trees", *Operations Research* 18 (1970), 1138–1162 (not read; unverified).
