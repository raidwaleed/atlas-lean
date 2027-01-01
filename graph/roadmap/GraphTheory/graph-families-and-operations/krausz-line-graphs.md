# Krausz's characterisation of finite line graphs

Let $G$ be a finite simple graph, possibly without vertices. It is a [line graph](is-line-graph.md) if it is isomorphic to the graph $L(H)$ of some finite simple graph $H$, which has the edges of $H$ as its vertices and in which two different edges of $H$ are adjacent when they have a common end.

The graph $G$ is a line graph if and only if there is a finite family $(K_i)_{i \in I}$ of sets of vertices of $G$ with these three properties:

- any two different vertices in the same set $K_i$ are adjacent;
- for every edge of $G$ there is exactly one index $i \in I$ such that both ends of the edge lie in $K_i$;
- for every vertex $v$ of $G$ there are at most two indices $i \in I$ with $v \in K_i$.

The sets may have fewer than two elements, and $K_i = K_j$ is allowed for $i \ne j$.

## Expansion

If $G = L(H)$, let $I$ be the set of the vertices of $H$, and let $K_x$ be the set of the edges of $H$ with the end $x$. An edge of $H$ lies in $K_x$ for its two ends $x$, and two different edges of $H$ have at most one common end, because $H$ is simple. Conversely, let such a family be given. For every vertex $v$ that lies in exactly $d < 2$ of the sets add $2 - d$ new indices $i$ with $K_i = \{v\}$. The three properties still hold, and now every vertex lies in $K_i$ for exactly two indices $i$. Let $H$ have the indices as its vertices, and for each vertex $v$ of $G$ an edge between the two indices that belong to $v$. Two different vertices $v$ and $w$ cannot belong to the same two indices, since they would be adjacent and the edge between them would lie in two of the sets. So $H$ is a simple graph whose edges correspond to the vertices of $G$. Two different vertices of $G$ are adjacent if and only if they lie in a common set $K_i$, that is, if and only if the corresponding edges of $H$ have a common end. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Krausz for the characterisation of line graphs by complete subgraphs, compare the statement with it, in particular whether sets with one element are allowed, and give the place.

## Depends on

- [Graphs that are line graphs](is-line-graph.md), for the definition
- [Isomorphic graphs](../../TheoryOfComputation/computational-complexity/descriptive-complexity/fagin-s-theorem/fagin-iso.md), for graph isomorphism

## Proof depends on

None.

## Related topics

- [Line graphs are claw-free](../independence-and-domination/claw-free-domination/is-claw-free-line-graph.md), for a necessary condition

## Sources

- J. Krausz, *Démonstration nouvelle d'une théorème de Whitney sur les réseaux*, Matematikai és Fizikai Lapok 50 (1943), 75–85 (not read; unverified).
