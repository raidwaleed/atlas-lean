# Two longest paths in a finite connected graph

Let $G$ be a finite connected simple graph; in particular $G$ has at least one vertex. A *path* in $G$ is a sequence of one or more different vertices in which any two consecutive vertices are adjacent, and a *longest path* is a path with the largest number of vertices among all paths in $G$.

Then any two longest paths in $G$ have at least one vertex in common.

## Expansion

Suppose that $P$ and $Q$ are longest paths without a common vertex, and that each of them has $m$ edges. As $G$ is connected, there are paths from a vertex of $P$ to a vertex of $Q$. A shortest one of them, from $x$ in $P$ to $y$ in $Q$, has at least one edge, and its inner vertices lie neither on $P$ nor on $Q$. One of the two ends of $P$ has a distance of at least $m/2$ edges from $x$ along $P$, and one of the two ends of $Q$ has a distance of at least $m/2$ edges from $y$ along $Q$. Go from this end of $P$ along $P$ to $x$, then to $y$, and then along $Q$ to this end of $Q$. This is a path with at least $m/2 + 1 + m/2$ edges, which is more than $m$, a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of West for the statement on two longest paths in a connected graph, compare the statement with it and give the place.

## Depends on

- [Connectedness by walks in a nonempty graph](reachability-and-connectedness/connected-iff.md), for connected graphs

## Proof depends on

- [Vertices of the path extracted from a walk](walks-and-distances/walks-and-paths/vertices-of-the-path-extracted-from-a-walk.md), for extracting a path between the same ends

## Sources

- D. B. West, *Introduction to Graph Theory*, second edition, Prentice Hall, 2001 (not read; unverified).
