# The centre of a finite tree

Let $T$ be a [tree](tree.md) with a finite vertex set $V$. For $v, w \in V$ let $d(v, w)$ be the number of edges of the path from $v$ to $w$ in $T$. The *eccentricity* of a vertex $v$ is $\max_{w \in V} d(v, w)$, and the *centre* of $T$ is the set of the vertices whose eccentricity is as small as possible.

Then the centre of $T$ consists of one vertex or of two adjacent vertices.

## Expansion

If $T$ has one vertex, this vertex is its centre. If $T$ has two vertices, they are adjacent and both belong to the centre. Let $T$ have at least three vertices, and let $T'$ be the graph that remains when all vertices of degree $1$ are removed. It is again a tree, and it has at least one vertex. For every vertex $v$ of $T$, each vertex at the largest distance from $v$ has degree $1$, because otherwise one of its neighbours would be farther away. The neighbour of a vertex of degree $1$ lies in $T'$. Therefore the eccentricity in $T'$ of a vertex of $T'$ is its eccentricity in $T$ minus $1$. A vertex of degree $1$ has a larger eccentricity than its neighbour, so it is not in the centre of $T$. It follows that $T$ and $T'$ have the same centre, and induction on the number of vertices finishes the proof. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Jordan for the centre of a tree, compare the statement with it and give the place.

## Depends on

- [Tree (undirected simple graph)](tree.md)

## Proof depends on

- [Unique paths in a tree](../reachability-and-connectedness/exists-unique-path.md)

## Related topics

- [The centroid of a finite tree](centroid-of-a-tree.md)

## Sources

- C. Jordan, "Sur les assemblages de lignes", *Journal für die reine und angewandte Mathematik* 70 (1869), 185–190 (not read; unverified).
- F. Harary, *Graph Theory*, Addison-Wesley, 1969 (not read; unverified).
