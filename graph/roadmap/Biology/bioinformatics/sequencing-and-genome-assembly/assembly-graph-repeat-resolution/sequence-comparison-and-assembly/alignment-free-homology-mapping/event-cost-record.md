# Cost record of one event in the plane sweep

Let $n \ge 0$. An *event record* for $n$ segments consists of

- a natural number, the cost of the update of the active tree;
- a [tree](../../../../../../ComputerScience/data-structures/binary-search-trees-and-balanced-trees/avl-tree/tree.md) of indices in $\{1, \dots, n\}$, the marks before the walk;
- a second tree of indices in $\{1, \dots, n\}$, the marks after the walk, together with a natural number, the cost of the walk.

The definition puts no condition on these data.

See [Counted sweep through a list of events](counted-sweep-through-events.md) for how the records arise.
