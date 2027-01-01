# Sorted endpoint events of a family of segments

Let $S$ be a family of $n \ge 0$ weighted segments $([b_i, e_i], w_i)$, $1 \le i \le n$, with integers $b_i \le e_i$. Segment $i$ has two *events*: a start event at the coordinate $b_i$ and an end event at the coordinate $e_i + 1$. Events are ordered by coordinate. At the same coordinate end events come before start events, and events of the same kind are ordered by the index $i$.

The counted procedure lists the start event and the end event of segment $1$, then those of segment $2$, and so on, at a cost of $2n$. It then sorts this list into increasing order by merge sort: a list of $\ell \ge 2$ entries is split into its first $\lceil \ell/2 \rceil$ and its last $\lfloor \ell/2 \rfloor$ entries, both parts are sorted in the same way, and the two sorted lists are merged by comparing their first entries, until one of the lists is empty. Each comparison costs $1$. It returns the sorted list, and its cost is the sum of the two costs.

See [Counted plane-sweep filter for weighted segments](counted-plane-sweep-filter.md) for the algorithm that starts with this step, and [Event coordinates](../../event-coords.md) for the set of coordinates alone.

## Remarks

The end event stands at $e_i + 1$ because segment $i$ is treated as the half-open interval $[b_i, e_i + 1)$.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy, S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics (2018), Section 2.2 (the events of the plane sweep), <https://doi.org/10.1093/bioinformatics/bty597> (PMC6129286).
