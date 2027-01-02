# Covering and packing by distance in finite trees

Let $T$ be a [tree](../../paths-cycles-connectivity/trees/tree.md) with a finite vertex set $V$; so $V$ is not empty, and it may have only one element. Let $d(u, v)$ be the [distance](../../paths-cycles-connectivity/extended-distance-between-vertices-of-a-simple-g/the-infimum-of-the-lengths-of-connecting-walks.md) of two vertices, the number of edges of the path between them, and let $k \ge 0$ be an integer. Then the following two numbers are equal:

- the smallest number of elements of a set $D \subseteq V$ such that for every $v \in V$ there is a $u \in D$ with $d(u, v) \le k$;
- the largest number of elements of a set $P \subseteq V$ such that $d(v, w) > 2k$ for any two distinct elements $v, w$ of $P$.

## Expansion

For sets $D$ and $P$ as in the statement, no $u \in D$ has distance at most $k$ from two elements of $P$, so $P$ has at most as many elements as $D$. To find sets of equal size, choose a root. As long as some vertex has distance greater than $k$ from all vertices chosen for $D$ so far, take such a vertex $v$ of largest depth, put $v$ into $P$, and put into $D$ the ancestor $u$ of $v$ at distance $k$ from $v$, or the root if the depth of $v$ is less than $k$. Then $u$ has distance at most $k$ from $v$ and from all those descendants of $u$ that had distance greater than $k$ from the vertices chosen before. So the path from $v$ to a vertex $w$ that is put into $P$ later passes through $u$, and $d(v, w) = k + d(u, w) > 2k$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Meir and Moon for the theorem that the packing number for the distance $2k$ and the covering number for the distance $k$ of a tree are equal, compare the statement with it and give the place.

## Depends on

- [Tree (undirected simple graph)](../../paths-cycles-connectivity/trees/tree.md)
- [The infimum of the lengths of connecting walks](../../paths-cycles-connectivity/extended-distance-between-vertices-of-a-simple-g/the-infimum-of-the-lengths-of-connecting-walks.md)

## Proof depends on

- [Unique paths in a tree](../../paths-cycles-connectivity/reachability-and-connectedness/exists-unique-path.md)

## Related topics

- [Domination number](domination-number.md), which is the first of the two numbers for $k = 1$

## Sources

- A. Meir and J. W. Moon, "Relations between packing and covering numbers of a tree", *Pacific Journal of Mathematics* 61 (1975), 225–233 (not read; unverified).
