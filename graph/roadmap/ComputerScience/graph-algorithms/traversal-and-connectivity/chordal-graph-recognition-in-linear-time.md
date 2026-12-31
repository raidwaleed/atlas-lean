# Lexicographic breadth-first search recognises chordal graphs in linear time from their adjacency lists

There is a deterministic algorithm that, given the adjacency lists of a finite simple graph $G$ with vertices $1, \dots, n$, where $n \ge 1$, and with $m$ edges, does the following in $O(n + m)$ steps of a random access machine with words of $O(\log(n + 1))$ bits:

- it computes a [lexicographic breadth-first order](lexicographic-breadth-first-order-of-a-chordal-graph.md) $v_1, \dots, v_n$ of $G$;
- it decides whether the reversed order $v_n, \dots, v_1$ is a perfect elimination order of $G$, and this is the case if and only if $G$ is chordal.

So the algorithm decides whether $G$ is chordal, and it returns a perfect elimination order when $G$ is chordal.

## Expansion

The search keeps the vertices without a number in a list of classes, one for each label, with the largest label first. When a vertex is numbered, its neighbours without a number are moved, class by class, into new classes placed directly before their old ones; with doubly linked lists this takes a time proportional to one plus the degree. For the test, let $p(v)$ be the last of the neighbours of $v$ that come before $v$, if there are any. The reversed order is a perfect elimination order exactly when, for each such $v$, the other neighbours of $v$ that come before $v$ are adjacent to $p(v)$. The adjacencies to be tested are collected at the vertices $p(v)$, and those collected at one vertex are tested together after its neighbours have been marked in an array. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Rose, Tarjan and Lueker's article for the linear-time implementation of the search and of the test, compare the statement with it and give the place.

## Depends on

- [A reversed lexicographic breadth-first order is a perfect elimination order exactly when the graph is chordal](lexicographic-breadth-first-order-of-a-chordal-graph.md)

## Proof depends on

- [A reversed lexicographic breadth-first order is a perfect elimination order exactly when the graph is chordal](lexicographic-breadth-first-order-of-a-chordal-graph.md)

## Sources

- D. J. Rose, R. E. Tarjan and G. S. Lueker, "Algorithmic aspects of vertex elimination on graphs", *SIAM Journal on Computing* 5(2) (1976), 266–283 (not read; unverified).
- M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, Academic Press, 1980 (not read; unverified).
