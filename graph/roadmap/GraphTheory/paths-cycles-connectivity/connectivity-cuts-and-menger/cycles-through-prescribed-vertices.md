# Cycles through prescribed vertices of a highly connected graph

Let $k \ge 2$ be an integer, and let $G$ be a finite simple graph that is [$k$-vertex-connected](vertex-connectivity/is-vertex-connected.md), that is, $G$ has more than $k$ vertices and stays connected after the deletion of any set of fewer than $k$ vertices. Let $X$ be a set of $k$ vertices of $G$. Then $G$ contains a cycle that passes through all vertices of $X$.

## Expansion

There is a cycle in $G$; let $C$ be one that contains as many vertices of $X$ as possible, and suppose that some $x \in X$ is not on $C$. Let $t$ be the smaller one of $k$ and the number of vertices of $C$. Then $G$ is $t$-connected too, and the fan lemma gives $t$ paths from $x$ to different vertices of $C$ that have no other vertex on $C$ and, in pairs, only $x$ in common. Their $t$ ends divide $C$ into $t$ arcs whose interiors are disjoint. If $C$ has at least $k$ vertices, at most $k - 1 < t$ of them are in $X$; otherwise all vertices of $C$ are ends. So some arc has no vertex of $X$ in its interior. Replace this arc by the two paths to its ends. The new cycle contains $x$ and all vertices of $X$ on $C$, which contradicts the choice of $C$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Dirac's article and in Diestel's book for the theorem on a cycle through $k$ given vertices of a $k$-connected graph, compare the statement with them and give the places.

## Depends on

- [$k$-vertex-connected graph](vertex-connectivity/is-vertex-connected.md)

## Proof depends on

- [The fan lemma for finite simple graphs](fan-lemma.md)
- [Cycles through each vertex of a 2-vertex-connected graph](vertex-connectivity/exists-cycle-through.md)

## Sources

- G. A. Dirac, "In abstrakten Graphen vorhandene vollständige 4-Graphen und ihre Unterteilungen", *Mathematische Nachrichten* 22 (1960), 61–85 (not read; unverified).
- R. Diestel, *Graph Theory*, Springer (not read; unverified).
