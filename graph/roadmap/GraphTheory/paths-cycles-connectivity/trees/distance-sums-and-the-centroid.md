# Distance sums and the centroid of a finite tree

Let $T$ be a [tree](tree.md) with a finite vertex set $V$. For $v, w \in V$ let $d(v, w)$ be the number of edges of the path from $v$ to $w$ in $T$, and let

$$D(v) = \sum_{w \in V} d(v, w).$$

Then the vertices $v$ for which $D(v)$ is as small as possible are exactly the vertices of the [centroid](centroid-of-a-tree.md) of $T$.

## Expansion

Let $n$ be the number of vertices. For an edge $uv$ let $n(u, v)$ be the number of vertices of the component of $T - uv$ that contains $u$. A step from $v$ to $u$ shortens by $1$ the distances to these vertices and lengthens by $1$ the distances to all others, so $D(u) - D(v) = n - 2 \, n(u, v)$. If $D(v)$ is smallest, then $n(u, v) \le n/2$ for every neighbour $u$ of $v$. So every component of $T - v$ has at most $n/2$ vertices, and $v$ is in the centroid. Conversely, if the centroid has one vertex, this is the only vertex at which $D$ is smallest. If it consists of two adjacent vertices $u$ and $v$, then $n(u, v) = n/2$, so $D(u) = D(v)$, and $D$ is smallest at both. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Zelinka for the median of a tree, compare the statement with it and give the place.

## Depends on

- [Tree (undirected simple graph)](tree.md)
- [The centroid of a finite tree](centroid-of-a-tree.md)

## Proof depends on

- [The centroid of a finite tree](centroid-of-a-tree.md)
- [Unique paths in a tree](../reachability-and-connectedness/exists-unique-path.md)

## Sources

- B. Zelinka, "Medians and peripherians of trees", *Archivum Mathematicum* 4 (1968), 87–95 (not read; unverified).
