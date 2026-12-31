# Lipton–Tarjan planar separator theorem

Every planar graph with $n$ vertices admits a small balanced vertex separator of size $O(\sqrt{n})$ computable in linear time, enabling divide-and-conquer algorithms and subexponential exact algorithms on planar graphs.

**Theorem (Lipton and Tarjan, 1979).** Let $G = (V, E)$ be an $n$-vertex planar graph with nonnegative real vertex weights summing to at most $1$. Then there exists a partition of $V$ into three disjoint sets $A, B, C$, some of which may be empty, such that:

1. No edge of $G$ has one endpoint in $A$ and the other in $B$.
2. Both $A$ and $B$ have total vertex weight at most $2/3$.
3. $|C| \le \sqrt{8n} = 2\sqrt{2n} \le 2.83\sqrt{n}$ (the last inequality is strict for $n > 0$).

Moreover, given $G$ by its adjacency lists, together with the weights, such a partition $(A, B, C)$ can be computed deterministically in $O(n)$ time, where an addition of two weights, or a comparison of a weight with another weight or with a fixed number, counts as one step.

In particular, there is an unweighted form: the vertices of every planar graph with $n$ vertices can be partitioned into three sets $A, B, C$ such that no edge joins $A$ to $B$, neither $A$ nor $B$ has more than $2n/3$ vertices, and $C$ has at most $2\sqrt{2n}$ vertices; and such a partition can be found in $O(n)$ time from the adjacency lists. For $n > 0$, give every vertex the weight $1/n$; for $n = 0$ the three sets are empty.

## Depends on

- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)

## Proof depends on

- [Edge and face bounds for planar graphs](../../../GraphTheory/planar-graphs-and-minors/edge-and-face-bounds-for-planar-graphs.md)
- [Planar embeddings in linear time](planar-embedding-in-linear-time.md)

## Expansion

Formalize combinatorial planar embeddings (rotation systems and faces), triangulations of planar graphs, and weighted vertex separators. Prove the two main steps:

1. The fundamental-cycle separator lemma. Let a plane triangulation have nonnegative vertex weights summing to at most $1$ and a rooted spanning tree in which every vertex is at distance at most $r$ from the root. Then some edge outside the tree closes a cycle with the tree such that the vertices inside the cycle and the vertices outside it each have total weight at most $2/3$. The cycle has at most $2r + 1$ vertices.
2. Breadth-first layering of a connected $G$. Let $L_i$ be the set of vertices at distance $i$ from a chosen vertex, empty for large $i$. If the total weight is at most $1/2$, take $A = V$ and $B = C = \emptyset$. Otherwise let $\ell_1$ be the least index for which $L_0 \cup \dots \cup L_{\ell_1}$ weighs more than $1/2$. There are indices $\ell_0 \le \ell_1 < \ell_2$ with $|L_{\ell_0}| + |L_{\ell_2}| + 2(\ell_2 - \ell_0 - 1) \le \sqrt{8n}$. Put $L_{\ell_0}$ and $L_{\ell_2}$ into $C$. If the levels strictly between them weigh at most $2/3$, take the heaviest of the three remaining parts as $A$ and the other two as $B$. If they weigh more, contract $L_0 \cup \dots \cup L_{\ell_0}$ to a root of weight $0$, delete $L_{\ell_2}$ and all later levels, add edges to obtain a triangulation, and apply step 1 with $r = \ell_2 - \ell_0 - 1$. Put the vertices of the cycle except the root into $C$. They are at most $2r$ vertices, because a cycle that avoids the root has at most $2r - 1$ vertices. Take the heavier side of the cycle, without the root, as $A$, and all other vertices outside $C$ as $B$. (If the contraction leaves the root and only one other vertex, put that vertex into $C$ and take the other two parts as $A$ and $B$.)

If $G$ is not connected and every component weighs at most $2/3$, the components can be grouped into $A$ and $B$, with $C$ empty. If one component weighs more than $2/3$, apply step 2 to it, and add the other components to the lighter of its two sides. For the running time, compute a planar embedding from the adjacency lists first; if an embedding is part of the input, this step is not needed.

## Sources

- R. J. Lipton and R. E. Tarjan, [“A Separator Theorem for Planar Graphs”](https://doi.org/10.1137/0136016), *SIAM Journal on Applied Mathematics* 36(2) (1979), 177–189: abstract; Theorem 4 and Corollary 2, pp. 182–183 (the separator bound); §3, pp. 184–188 (the adjacency-list input and linear-time construction).
