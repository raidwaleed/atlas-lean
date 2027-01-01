# Normal spanning trees of countable connected graphs

Let $G$ be a connected simple graph whose vertex set is countable, finite or infinite, and let $r$ be a vertex of $G$. A spanning tree $T$ of $G$ is a [tree](../../paths-cycles-connectivity/trees/tree.md) with the same vertices as $G$ whose edges are edges of $G$. It is *normal* with the root $r$ if for every edge $uv$ of $G$ the vertex $u$ lies on the path in $T$ from $r$ to $v$, or the vertex $v$ lies on the path in $T$ from $r$ to $u$.

Then $G$ has a normal spanning tree with the root $r$.

## Expansion

For a tree that contains $r$ call two vertices *comparable* if one of them lies on the path in the tree from $r$ to the other one. List the vertices of $G$ as a finite or infinite sequence. Build finite trees $T_0, T_1, \dots$ in $G$, beginning with the tree $T_0$ that consists of $r$, such that for each $n$ the following holds: if a path of $G$ with at least one edge has its two ends in $T_n$ and no inner vertex in $T_n$, its ends are comparable in $T_n$. If $T_n$ does not contain all vertices of $G$, let $v$ be the first vertex in the list that is not in $T_n$, and let $D$ be the set of all vertices that can be reached from $v$ in $G$ without a vertex of $T_n$. As $G$ is connected, some vertices of $T_n$ have neighbours in $D$. Any two of these are comparable, because a path through $D$ joins them; let $x$ be the one that is farthest from $r$ in $T_n$. Let $T_{n+1}$ arise from $T_n$ by adding a path from $x$ to $v$ all of whose vertices except $x$ lie in $D$. The condition holds again: a path as in the condition with an end among the new vertices has all its inner vertices in $D$, and its other end is a new vertex as well or is a vertex of $T_n$ with a neighbour in $D$, which lies on the path in $T_n$ from $r$ to $x$. The union of the trees $T_n$ is a spanning tree of $G$, and the two ends of every edge of $G$ belong to some $T_n$, where they are comparable. The paths can be chosen without the axiom of choice, as a countable graph has only countably many finite paths, which can be listed. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Jung for the existence of normal spanning trees in countable connected graphs, compare the definition of a normal tree and the statement with it and give the place.

## Depends on

- [Tree (undirected simple graph)](../../paths-cycles-connectivity/trees/tree.md), for the definition
- [Connectedness by walks in a nonempty graph](../../paths-cycles-connectivity/reachability-and-connectedness/connected-iff.md), for connected graphs

## Proof depends on

- [Unique paths in a tree](../../paths-cycles-connectivity/reachability-and-connectedness/exists-unique-path.md), for the paths in the tree

## Related topics

- [A connected graph admits a spanning tree](../../paths-cycles-connectivity/reachability-and-connectedness/exists-is-tree-le.md), for spanning trees without the condition on the edges, and for vertex sets of any size

## Sources

- H. A. Jung, *Wurzelbäume und unendliche Wege in Graphen*, Mathematische Nachrichten 41 (1969), 1–22 (not read; unverified).
