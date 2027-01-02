# Counted predecessor search in a binary tree

Let the keys lie in a linearly ordered set, and let $T$ be a [binary tree with cached heights](../../../../../../ComputerScience/data-structures/binary-search-trees-and-balanced-trees/avl-tree/tree.md): it is empty, or it has a left subtree $A$, a key $k$ and a right subtree $B$. The *counted predecessor search* takes $T$, a bound $b$ that is a key or absent, and a fallback that is a key or absent. It returns a key or nothing, with a cost, by recursion on $T$. All costs below are added.

- If $T$ is empty, return the fallback at cost $0$.
- Otherwise charge $1$ for visiting the root.
  - If there is no bound, continue in $B$ with the fallback $k$.
  - If there is a bound $b$, charge $1$ for comparing $k$ with $b$. If $k < b$, continue in $B$ with the fallback $k$. If $k \ge b$, continue in $A$ with the same fallback as before.

The cached heights are not used.

See [Counted marking walk of the plane sweep](counted-marking-walk.md) for its use.
