# The fan lemma for finite simple graphs

Let $k \ge 1$ be an integer, and let $G$ be a finite simple graph that is [$k$-vertex-connected](vertex-connectivity/is-vertex-connected.md), that is, $G$ has more than $k$ vertices and stays connected after the deletion of any set of fewer than $k$ vertices. Let $x$ be a vertex of $G$, and let $U$ be a set of at least $k$ vertices of $G$ that does not contain $x$.

Then there are $k$ paths in $G$ such that each of them starts at $x$, ends at a vertex of $U$ and contains no other vertex of $U$, and any two of them have only the vertex $x$ in common.

## Expansion

Add to $G$ a new vertex $y$ that is adjacent to exactly the vertices in $U$. Let $C$ be a set of fewer than $k$ vertices of $G$ that does not contain $x$. Then $U$ has a vertex outside $C$, and $G$ without $C$ is connected, so there is a path from $x$ to $y$ that avoids $C$. By Menger's theorem there are $k$ paths from $x$ to $y$ such that any two of them have only $x$ and $y$ in common. The vertex before $y$ on each of them lies in $U$. Cut each path at its first vertex in $U$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Dirac's article and in Diestel's book for the fan version of Menger's theorem, compare the statement with them and give the places.

## Depends on

- [$k$-vertex-connected graph](vertex-connectivity/is-vertex-connected.md)

## Proof depends on

- [Menger's theorem, vertex form](menger-s-theorem/menger-vertex.md)

## Related topics

- [Cycles through prescribed vertices of a highly connected graph](cycles-through-prescribed-vertices.md)

## Sources

- G. A. Dirac, "In abstrakten Graphen vorhandene vollständige 4-Graphen und ihre Unterteilungen", *Mathematische Nachrichten* 22 (1960), 61–85 (not read; unverified).
- R. Diestel, *Graph Theory*, Springer (not read; unverified).
