# The centroid of a finite tree

Let $T$ be a [tree](tree.md) with $n$ vertices, where $n \ge 1$ is finite. For a vertex $v$ let $m(v)$ be the largest number of vertices of a connected component of the graph $T - v$ that remains when $v$ is removed, and put $m(v) = 0$ if $n = 1$. The *centroid* of $T$ is the set of the vertices $v$ for which $m(v)$ is as small as possible.

Then a vertex $v$ belongs to the centroid if and only if $m(v) \le n/2$. The centroid consists of one vertex or of two adjacent vertices. If it consists of two vertices $v$ and $w$, then $m(v) = m(w) = n/2$.

## Expansion

For an edge $uv$ let $n(u, v)$ be the number of vertices of the component of $T - uv$ that contains $u$. Then $n(u, v) + n(v, u) = n$, and $m(v)$ is the largest of the numbers $n(u, v)$ for the neighbours $u$ of $v$, if there are any. If $m(v) = n(u, v) > n/2$ for a neighbour $u$ of $v$, then one component of $T - u$ has $n - n(u, v) < m(v)$ vertices, and every other component has at most $n(u, v) - 1$ vertices, so $m(u) < m(v)$. Hence $m(v) \le n/2$ for every vertex $v$ of the centroid. Now let $v \ne w$ be vertices with $m(v) \le n/2$ and $m(w) \le n/2$. Let $v'$ be the neighbour of $v$ on the path from $v$ to $w$, and $w'$ the neighbour of $w$ on this path. The component of $T - vv'$ that contains $v$ and the component of $T - ww'$ that contains $w$ are disjoint, and each of them has at least $n/2$ vertices. So together they contain all vertices, which gives $v' = w$ and $m(v) = m(w) = n/2$. Since $T$ has no cycle with three vertices, there are at most two such vertices. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Jordan for the second kind of centre of a tree, defined by the numbers of vertices of the branches, compare the statement with it and give the place.

## Depends on

- [Tree (undirected simple graph)](tree.md)

## Proof depends on

- [Unique paths in a tree](../reachability-and-connectedness/exists-unique-path.md)

## Related topics

- [The centre of a finite tree](centre-of-a-tree.md)

## Sources

- C. Jordan, "Sur les assemblages de lignes", *Journal für die reine und angewandte Mathematik* 70 (1869), 185–190 (not read; unverified).
- F. Harary, *Graph Theory*, Addison-Wesley, 1969 (not read; unverified).
