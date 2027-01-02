# Counted plane-sweep filter for weighted segments

Let $S$ be a family of $n \ge 0$ weighted segments $([b_i, e_i], w_i)$, $1 \le i \le n$, with integers $b_i \le e_i$ and scores $w_i$ in a linearly ordered set. The *counted plane-sweep filter* of $S$ is the following procedure.

1. Form and sort the $2n$ start and end events of $S$, as on [Sorted endpoint events](sorted-endpoint-events.md).
2. Run the [counted sweep](counted-sweep-through-events.md) through the sorted list, starting with an empty tree of active segments and an empty tree of marked indices.

It returns the final tree of marked indices and the list of [event records](event-cost-record.md) of the sweep, one for each event, in the order of the events. Its cost is the sum of the costs of the two steps. For $n = 0$ it returns the empty tree and the empty list at cost $0$.

See [Plane-sweep filtering of dominated alignment segments](plane-sweep-filtering-of-dominated-alignment-segments.md) for what the filter returns and for bounds on its cost.

## Remarks

The cost counts the creation of the events, the comparisons of merge sort, one unit for taking up each event, the counted operations on the two height-balanced trees, and the searches and comparisons of the marking walks. Reading a segment and keeping the records are free, and scores and numbers are compared in one step whatever their size. So the cost is a number of operations, not a running time or a bit complexity.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy, S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics (2018), Section 2.2 (the plane-sweep algorithm), <https://doi.org/10.1093/bioinformatics/bty597> (PMC6129286).
