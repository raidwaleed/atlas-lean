# A reversed lexicographic breadth-first order is a perfect elimination order exactly when the graph is chordal

Let $G$ be a finite simple graph with $n \ge 1$ vertices. The graph $G$ is *chordal* if every cycle of length at least $4$ in $G$ has a chord, that is, an edge of $G$ between two vertices of the cycle that are not consecutive on it.

For an order $v_1, \dots, v_n$ of the vertices and $1 \le i \le n$, let the *label* of a vertex $v$ before step $i$ be the sequence $(b_1, \dots, b_{i-1})$ in which $b_j = 1$ if $v$ is adjacent to $v_j$, and $b_j = 0$ if not. The order is a *lexicographic breadth-first order* if, for each $i$, the label of $v_i$ before step $i$ is the largest, in the lexicographic order with $0 < 1$, among the labels of $v_i, v_{i+1}, \dots, v_n$ before step $i$. Ties may be broken in any way, so such an order exists and can start at any vertex.

An order $u_1, \dots, u_n$ of the vertices is a *perfect elimination order* if, for each $i$, any two distinct neighbours of $u_i$ among $u_{i+1}, \dots, u_n$ are adjacent.

Let $v_1, \dots, v_n$ be a lexicographic breadth-first order of $G$. Then the reversed order $v_n, v_{n-1}, \dots, v_1$ is a perfect elimination order if and only if $G$ is chordal.

## Expansion

If the reversed order is a perfect elimination order, take the vertex of a cycle of length at least $4$ that comes first in it: its two neighbours on the cycle are adjacent, and they form a chord. For the converse one uses this property of the search: if $a$ comes before $b$ and $b$ before $c$, and $a$ is adjacent to $c$ but not to $b$, then some vertex before $a$ is adjacent to $b$ but not to $c$. If a vertex of a chordal graph has two earlier neighbours that are not adjacent, repeated use of this property, with the earliest possible vertex each time, extends the induced path through these three vertices at alternate ends without stopping, which is impossible in a finite graph. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Rose, Tarjan and Lueker's article for the theorem that lexicographic breadth-first search gives a perfect elimination order of a chordal graph, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. J. Rose, R. E. Tarjan and G. S. Lueker, "Algorithmic aspects of vertex elimination on graphs", *SIAM Journal on Computing* 5(2) (1976), 266–283 (not read; unverified).
- M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, Academic Press, 1980 (not read; unverified).
