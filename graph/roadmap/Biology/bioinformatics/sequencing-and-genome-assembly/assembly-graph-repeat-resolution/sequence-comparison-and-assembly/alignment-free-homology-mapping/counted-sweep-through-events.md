# Counted sweep through a list of events

Let $S$ be a family of $n \ge 0$ weighted segments $([b_i, e_i], w_i)$, $1 \le i \le n$, with integers $b_i \le e_i$ and scores $w_i$ in a linearly ordered set. The *key* of segment $i$ is the triple $(w_i, b_i, i)$, and keys are compared by score, then by start, then by index. An event consists of an integer coordinate, a kind (start or end) and an index in $\{1, \dots, n\}$.

The *counted sweep* takes a list of events, a tree $T$ of keys (the active tree) and a tree $M$ of indices (the marks). It returns a tree of indices and a list of [event records](event-cost-record.md), with a cost, by recursion on the list.

- For the empty list it returns $M$ and the empty list, at cost $0$.
- Let the first event have coordinate $x$ and index $i$, and let $E$ be the list of the other events.
  1. *Update.* Insert the key of segment $i$ into $T$ if the event is a start event, and delete it from $T$ if it is an end event, by [counted AVL insertion](../../../../../../ComputerScience/data-structures/binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/insert-t.md) or [counted AVL deletion](../../../../../../ComputerScience/data-structures/binary-search-trees-and-balanced-trees/avl-tree/avl-height-and-operation-counts/erase-t.md). Let $T'$ be the result.
  2. *Walk.* If $E$ is nonempty, its first event has a coordinate greater than $x$, and $T'$ is nonempty, make a [marking walk](counted-marking-walk.md) in $T'$ with $n + 1$ searches allowed, no previous key, and marks $M$. Otherwise make no walk: the marks stay $M$, at cost $0$. Let $M'$ be the resulting marks.
  3. Charge $1$ for the event, the cost of the update and the cost of the walk.
  4. Continue with the list $E$, the active tree $T'$ and the marks $M'$. Return the marks that this gives, and its list of records with one record put in front: the cost of the update, the marks $M$, and the marks $M'$ with the cost of the walk.

See [Counted plane-sweep filter for weighted segments](counted-plane-sweep-filter.md) for the run on the sorted events of $S$ with both trees empty.

## Remarks

The definition does not ask that the list be sorted or that it come from $S$.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy, S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics (2018), Section 2.2 (the plane-sweep algorithm), <https://doi.org/10.1093/bioinformatics/bty597> (PMC6129286).
