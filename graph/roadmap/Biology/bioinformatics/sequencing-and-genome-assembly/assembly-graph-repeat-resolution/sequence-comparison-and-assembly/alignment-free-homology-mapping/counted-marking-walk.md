# Counted marking walk of the plane sweep

Let $n \ge 0$, and let scores lie in a linearly ordered set. A key is a triple $(w, b, i)$ of a score $w$, an integer $b$ and an index $i \in \{1, \dots, n\}$, and keys are compared by $w$, then by $b$, then by $i$.

The *counted marking walk* takes a tree $T$ of keys, a number $f \ge 0$ of searches that are still allowed, a key $p$ or no key (the previous key), and a tree $M$ of indices (the marks). It returns a tree of indices, with a cost, by recursion on $f$. All costs below are added.

- If $f = 0$, return $M$ at cost $0$.
- If $f \ge 1$, search $T$ by [counted predecessor search](counted-predecessor-search.md) with bound $p$, or without a bound if there is no previous key, and without a fallback. This costs one more than the search itself.
  1. If the search finds nothing, return $M$.
  2. Otherwise let $k = (w, b, i)$ be the key found. If there is a previous key, compare its score with $w$ at cost $1$, and return $M$ if they differ.
  3. Look up $i$ in $M$ by [counted AVL search](../../../../../../ComputerScience/data-structures/binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/contains-t.md), and return $M$ if it is found.
  4. Otherwise insert $i$ into $M$ by [counted AVL insertion](../../../../../../ComputerScience/data-structures/binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/insert-t.md), and continue with $f - 1$ allowed searches, the previous key $k$ and the new marks.

See [Counted sweep through a list of events](counted-sweep-through-events.md) for where the walk is made, and [Early-stopping marking walk](../../mark-walk.md) for a walk through a list.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy, S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics (2018), Section 2.2 (the marking of good segments), <https://doi.org/10.1093/bioinformatics/bty597> (PMC6129286).
