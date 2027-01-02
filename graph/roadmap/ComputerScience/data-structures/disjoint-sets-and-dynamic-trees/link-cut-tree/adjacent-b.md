# Adjacency test

Let $V$ be a type of vertex labels with decidable equality. Choose $a,b \in V$, possibly equal,
and a [rooted ordered tree](../euler-tour-tree/tree.md) $t$ with labels in $V$, allowing
repetitions. Write $r$ for the root label and $c_1, \dots, c_k$ for the list of child subtrees,
which may be empty.

The Boolean adjacency test for $a$ and $b$ in $t$ returns true if at least one of the following
conditions holds, and false otherwise:

- $r = a$ and some $c_i$ has root label $b$;
- $r = b$ and some $c_i$ has root label $a$;
- the test for $a$ and $b$ returns true in some $c_i$.

## Related pages

For the connection with [adjacency in a rooted tree](adjacent.md), see
[correctness of the adjacency test](adjacent-b-eq-true-iff.md).

See [cutting an edge of a link-cut tree](cut-edge.md) for the guard checked before cutting:
given any [link-cut tree state](state.md), does the test return true in at least one tree of
its represented forest?
