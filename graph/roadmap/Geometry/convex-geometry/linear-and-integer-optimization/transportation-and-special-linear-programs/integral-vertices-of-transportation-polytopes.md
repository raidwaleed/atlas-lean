# Vertices of two-index transportation polytopes with integer marginals

Let $m, n \ge 1$ be integers, and let $a = (a_1, \dots, a_m)$ and $b = (b_1, \dots, b_n)$ be vectors of nonnegative integers with $\sum_{i=1}^m a_i = \sum_{j=1}^n b_j$. The two-index transportation polytope with marginals $a$ and $b$ is the set

$$T(a, b) = \Bigl\{ x \in \mathbb{R}^{m \times n} : x_{ij} \ge 0 \text{ for all } i, j, \; \sum_{j=1}^n x_{ij} = a_i \text{ for all } i, \; \sum_{i=1}^m x_{ij} = b_j \text{ for all } j \Bigr\}.$$

It is a [polytope](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/is-polytope.md), since $0 \le x_{ij} \le a_i$ on it. A vertex of $T(a, b)$ is a point of $T(a, b)$ that lies on no open segment between two distinct points of $T(a, b)$.

Every vertex of $T(a, b)$ is a matrix with integer entries.

## Expansion

Because $\sum_i a_i = \sum_j b_j$, the set $T(a, b)$ is also given by the inequalities $\sum_j x_{ij} \le a_i$, $-\sum_i x_{ij} \le -b_j$ and $-x_{ij} \le 0$: adding the first two families shows that each of them holds with equality. The matrix of the first two families is the incidence matrix of the directed graph with one arc from each destination to each source, so it is totally unimodular. It stays so when the rows of the inequalities $-x_{ij} \le 0$ are added. The right-hand side is integral, so all vertices are integral. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Hoffman and Kruskal for the integrality of the vertices of transportation problems, compare the statement with it and give the place.

## Depends on

- [Polytope](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/is-polytope.md)

## Proof depends on

- [Totally unimodular matrix](../total-dual-integrality/totally-unimodular-matrix.md)
- [Total unimodularity of directed and bipartite incidence matrices](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/bipartite-and-directed-incidence-total-unimodularity.md)
- [Adjoining signed coordinate rows preserves total unimodularity](../total-dual-integrality/adjoining-signed-coordinate-rows.md)
- [Totally unimodular systems have integral vertices](../total-dual-integrality/totally-unimodular-systems-have-integral-vertices.md)

## Sources

- A. J. Hoffman and J. B. Kruskal, *Integral boundary points of convex polyhedra*, in: H. W. Kuhn and A. W. Tucker (eds.), Linear Inequalities and Related Systems, Annals of Mathematics Studies 38, Princeton University Press, 1956, 223–246 (not read; unverified).
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (not read; unverified).
