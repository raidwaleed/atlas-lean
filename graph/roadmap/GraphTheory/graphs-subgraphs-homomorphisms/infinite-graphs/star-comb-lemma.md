# The star-comb lemma

Let $G$ be a connected simple graph, with any number of vertices, and let $U$ be an infinite set of vertices of $G$. All paths are finite, and a path may consist of a single vertex.

- A *comb* in $G$ with teeth in $U$ consists of a [ray](../../paths-cycles-connectivity/rays-and-ends-of-infinite-graphs/is-ray.md) $R$ of $G$ and infinitely many paths in $G$, no two of which have a common vertex, such that each of them begins at a vertex of $R$, has no other vertex on $R$ and ends at a vertex of $U$.
- A *subdivided star* in $G$ with leaves in $U$ consists of a vertex $c$ of $G$ and infinitely many paths in $G$ with at least one edge, each of which begins at $c$ and ends at a vertex of $U$, such that any two of them have only the vertex $c$ in common.

Then $G$ contains a comb with teeth in $U$ or a subdivided star with leaves in $U$.

## Expansion

Choose different vertices $u_0, u_1, u_2, \dots$ of $U$, and build finite trees $T_0, T_1, \dots$ in $G$ as follows. The tree $T_0$ consists of $u_0$. If $u_{n+1}$ belongs to $T_n$, let $T_{n+1} = T_n$; otherwise add to $T_n$ a shortest path in $G$ from $T_n$ to $u_{n+1}$. These choices use the axiom of dependent choice. The union $T$ of these trees is an infinite tree. If an edge of $T$ is removed, each of the two parts of $T$ contains some $u_i$: if the edge was added with the path to $u_{n+1}$, one part contains $u_0$ and the other one $u_{n+1}$.

If some vertex $c$ has infinitely many neighbours in $T$, take for each neighbour $w$ the path in $T$ from $c$ through $w$ to one of the $u_i$ in the part of $T$ that contains $w$ when the edge $cw$ is removed. These paths form a subdivided star. Otherwise every vertex of $T$ has only finitely many neighbours in $T$, and by König's lemma $T$ contains a ray $R$ with the vertices $r_0, r_1, \dots$. Remove the edges of $R$ from $T$, and let $S_i$ be the part that contains $r_i$. If $S_i$ contains some $u_j$, take the path in $S_i$ from $r_i$ to it. These paths have pairwise no common vertex, and there are infinitely many of them: otherwise, for some large $i$, the removal of the edge $r_i r_{i+1}$ from $T$ would leave a part without any $u_j$. So they form a comb with $R$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Diestel for the star-comb lemma, compare the definition of a comb, in particular paths that consist of one vertex, and the statement with it and give the place.

## Depends on

- [Ray of a graph](../../paths-cycles-connectivity/rays-and-ends-of-infinite-graphs/is-ray.md), for the definition
- [Connectedness by walks in a nonempty graph](../../paths-cycles-connectivity/reachability-and-connectedness/connected-iff.md), for connected graphs

## Proof depends on

- [König's lemma for finitely branching graphs](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md), for a ray in an infinite tree in which every vertex has finitely many neighbours, with each edge read in both directions
- [Unique paths in a tree](../../paths-cycles-connectivity/reachability-and-connectedness/exists-unique-path.md), for the paths in the tree

## Sources

- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2017 (not read; unverified).
