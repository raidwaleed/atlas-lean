# Recovering a marker order by Prim's algorithm

Let $V$ be a set of $n$ markers, labelled $0, \dots, n-1$, let the bijection $r \colon V \to \{1, \dots, n\}$ give the position of each marker in the true order, and let $w$ be a real weight on the unordered pairs of markers that is [semi-linear](semi-linear-weight.md) for $r$. Suppose that the complete graph on $V$ with weights $w$ has exactly one [minimum spanning tree](../../../../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/is-minimum-spanning-tree-iff.md).

Run [Prim's algorithm](../../../../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/prim-s-algorithm/prim.md) on this complete graph with weights $w$ from any marker as the root, where the vertices and the neighbours of each vertex are listed in increasing order of label. The algorithm returns a parent, or no parent, for each marker.

**Theorem.**

1. The graph on $V$ in which two different markers are adjacent when one is the parent of the other is the path in the true order: two markers are adjacent when their positions under $r$ differ by $1$.
2. The run inspects at most $n^2$ entries of the neighbour lists and compares the weight of an edge with a key at most $n^2$ times. Each of the five event counts of its priority queue is at most

$$
20\,(2n + n^2)\,(\lfloor \log_2 (n+1) \rfloor + 1) + n^2 .
$$

The input of the algorithm is the weight and the root, not the order $r$. A root exists only if $n \ge 1$.

See [Optimal marker order for semi-linear weights](semi-linear-weights-and-the-minimum-spanning-tree-marker-order.md) for why the unique minimum spanning tree is this path.

## Remarks

The counts are numbers of operations on weights, positions and queue entries, not a bit complexity.

## Related results

- [Prim's algorithm returns a minimum spanning tree](../../../../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/prim-s-algorithm/prim-minimum-spanning-tree.md)

## Sources

- Y. Wu, P. R. Bhat, T. J. Close, S. Lonardi, "Efficient and accurate construction of genetic linkage maps from the minimum spanning tree of a graph", PLoS Genetics 4(10) (2008) e1000212, Materials and Methods (ordering markers) and Lemma 1 of Supplementary Text S1, <https://doi.org/10.1371/journal.pgen.1000212>, PMCID PMC2556103.
