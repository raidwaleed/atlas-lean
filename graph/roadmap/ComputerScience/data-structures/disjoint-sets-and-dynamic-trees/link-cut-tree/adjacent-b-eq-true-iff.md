# Correctness of the adjacency test

Let $V$ be a type of vertex labels with decidable equality, and let $t$ be any
[rooted ordered tree](../euler-tour-tree/tree.md) with labels in $V$. Labels may repeat.

For any $a,b \in V$, possibly equal, the [adjacency test](adjacent-b.md) for $a$ and $b$ in $t$
returns true if and only if $a$ and $b$ are [adjacent](adjacent.md) in $t$: some parent and
its child in $t$ have labels $a$ and $b$ in either order.
