# Finger search in a level-linked tree

Let $b \ge 2$ be a fixed integer. Consider a rooted ordered tree in which all leaves have the same depth and every node that is not a leaf has at least $2$ and at most $b$ children. Its leaves, from left to right, are $x_1, \dots, x_n$ with $n \ge 1$, and they store keys $k_1 < k_2 < \cdots < k_n$ from a totally ordered set. The tree is *level-linked*: every node stores pointers to its parent, to its children in their order, and to the nodes directly to the left and to the right of it on its level (a null pointer where there is no such node). Every node also stores the smallest key of a leaf in its subtree.

A *finger* is a pointer to a leaf $x_i$. For a key $y$ of the ordered set, which need not be stored in the tree, let $j$ be the largest index with $k_j \le y$, and let $j = 0$ if $y < k_1$.

Then there are an algorithm on a [pointer machine](pointer-machine.md), in which a comparison of two keys costs one unit, and a constant $c$ that depends only on $b$ with the following property. Given the finger $x_i$ and the key $y$, the algorithm finds the leaf $x_j$, or reports that $j = 0$, in time at most

$$c \, \bigl( 1 + \log_2 (1 + |i - j|) \bigr).$$

## Expansion

Let first $y \ge k_i$. Start at $v = x_i$. If $y$ is smaller than all keys below the right neighbour $w$ of $v$, or if $w$ does not exist, then $x_j$ lies below $v$. Otherwise, if $y$ is smaller than all keys below the right neighbour of $w$, or if this neighbour does not exist, then $x_j$ lies below $w$. In both cases go down to $x_j$, using the stored smallest keys. Otherwise replace $v$ by its parent. If $v$ has height $h$ and the algorithm goes up, all leaves below $w$ lie strictly between $x_i$ and $x_j$, and there are at least $2^h$ of them. Now let $y < k_i$, and start again at $v = x_i$. If $y$ is at least the smallest key below $v$, then $x_j$ lies below $v$. Otherwise, if $v$ has no left neighbour, then $j = 0$, and this is reported. Otherwise, if $y$ is at least the smallest key below the left neighbour $w$ of $v$, then $x_j$ lies below $w$. Otherwise replace $v$ by its parent. If the algorithm goes up from the height $h$, the at least $2^h$ leaves below $w$ have indices strictly between $j$ and $i$, also for $j = 0$. So in both cases the largest height that is reached is at most $1 + \log_2(1 + |i - j|)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Brown and Tarjan and in the one of Huddleston and Mehlhorn for the bound on a search from a finger in a level-linked tree, compare the statement with it, in particular the degrees, the place of the keys and the definition of the distance, and give the place.

## Depends on

- [Pointer machine](pointer-machine.md)

## Proof depends on

None.

## Related topics

- [Dynamic finger bound](../distribution-sensitive-bst-bounds/dynamic-finger-bound.md)

## Sources

- M. R. Brown and R. E. Tarjan, "Design and analysis of a data structure for representing sorted lists", *SIAM Journal on Computing* 9 (1980), 594–614 (not read; unverified).
- S. Huddleston and K. Mehlhorn, "A new data structure for representing sorted lists", *Acta Informatica* 17 (1982), 157–184 (not read; unverified).
