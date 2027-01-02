# Correct replies to geometric oracle queries

A reply is correct for a query exactly when it meets the corresponding condition below. All query and reply vectors are rational, but comparisons range over real points of the indicated sets.

- **Strong separation.** For a well-described polyhedron $P\subseteq\mathbb R^n$ and $y\in\mathbb Q^n$, confirm $y\in P$ if true, or give $c\in\mathbb Q^n$ with $c^\top x<c^\top y$ for every $x\in P$.
- **Strong optimization.** For $P$ and $c\in\mathbb Q^n$, report $P=\emptyset$ if true, give $x^*\in P\cap\mathbb Q^n$ maximizing $c^\top x$ over $P$, or give $z\in\mathbb Q^n$ with $c^\top z>0$ and $x+tz\in P$ for every $x\in P$ and real $t\ge0$. When $P$ is empty, every direction belongs to its recession cone; a ray reply still requires positive gain.

For any convex body $K\subseteq\mathbb R^n$ and any real $\delta>0$, write $S(K,\delta)$ for the points at Euclidean distance at most $\delta$ from $K$ and $S(K,-\delta)$ for the centers of closed $\delta$-balls contained in $K$. In the two weak queries below, $K$ is centered and the tolerance $\delta$ is a positive rational.

- **Weak membership.** For $y\in\mathbb Q^n$, a yes answer requires $y\in S(K,\delta)$ and a no answer requires $y\notin S(K,-\delta)$. Both answers may be correct.
- **Weak optimization.** For $c\in\mathbb Q^n$, give $y\in S(K,\delta)\cap\mathbb Q^n$ such that $c^\top x\le c^\top y+\delta$ for every $x\in S(K,-\delta)$, or report that $S(K,-\delta)$ is empty if it is. This last answer concerns the inner set, not $K$ itself.

## Depends on

- [Well-described polyhedron](well-described-polyhedron.md): the set for strong queries.
- [Centered convex body with rational ball data](centered-convex-body.md): the set for weak queries.
- [Strong and weak geometric oracle queries](geometric-oracle-query.md): the four input types.
- [Reply types for geometric oracle queries](geometric-oracle-replies.md): the alternatives for each query.
- [Recession cone](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/recession-cone.md): directions for strong optimization, including the empty case.
- [Inner parallel set](inner-parallel-set.md): the inner tolerance region.

## Proof depends on

None.

## Sources

- M. Grotschel, L. Lovasz, A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", Combinatorica 1 (1981).
- M. Grotschel, L. Lovasz, A. Schrijver, "Geometric Algorithms and Combinatorial Optimization", Springer (1988).
- O. Fercoq, "PageRank optimization applied to spam detection", arXiv:1203.1457v1, Section 3, Definitions 1-2 (citing GLS Definition 6.2.2 and Problem 2.1.4).
- R. O'Donnell, CMU 15-859E Lecture 9 (Fall 2011), Definitions 9.3-9.4 and Theorems 9.7 and 9.9 (strong separation, weak membership, weak optimization).
- D. Dadush, C. Peikert, S. Vempala, "Enumerative Lattice Algorithms in Any Norm via M-Ellipsoid Coverings", arXiv:1011.5666v4, Appendix B.2 (centered convex bodies; note GLS centers the outer ball at $0$).
