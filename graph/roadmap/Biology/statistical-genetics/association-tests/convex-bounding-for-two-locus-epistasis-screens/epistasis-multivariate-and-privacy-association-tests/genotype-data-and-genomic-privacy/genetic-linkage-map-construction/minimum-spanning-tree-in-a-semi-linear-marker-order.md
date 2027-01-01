# Minimum spanning tree in a semi-linear marker order

Let $V$ be a set of $n \ge 1$ markers, let the bijection $r \colon V \to \{1, \dots, n\}$ give the position of each marker, and let $w$ be a real weight on the unordered pairs of markers that is [semi-linear](semi-linear-weight.md) for $r$: $w(\{i,j\}) \le w(\{a,b\})$ whenever $r(a) \le r(i) < r(j) \le r(b)$.

**Theorem.** The path in which two markers are adjacent when their positions under $r$ differ by $1$ is a [minimum spanning tree](../../../../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/is-minimum-spanning-tree-iff.md) of the complete graph on $V$ with weights $w$. That is, it is a tree on $V$, and the sum of $w$ over its edges is at most the sum over the edges of any tree on $V$.

The weights may be zero, negative or tied.

See [Optimal marker order for semi-linear weights](semi-linear-weights-and-the-minimum-spanning-tree-marker-order.md) for the consequences for Hamiltonian paths and for a unique minimum spanning tree.

## Proof sketch

(outline; not compared with the source's proof)

In the true order, every non-adjacent pair encloses each adjacent pair lying between its endpoints, so its weight is at least theirs. Any spanning tree using a non-adjacent edge can therefore exchange it for an enclosed adjacent edge that reconnects the two components without increasing the weight; this exchange argument shows the path of adjacent pairs is a minimum spanning tree.

## Sources

- Y. Wu, P. R. Bhat, T. J. Close, S. Lonardi, "Efficient and accurate construction of genetic linkage maps from the minimum spanning tree of a graph", PLoS Genetics 4(10) (2008) e1000212, Materials and Methods (ordering markers) and Lemma 1 of Supplementary Text S1, <https://doi.org/10.1371/journal.pgen.1000212>, PMCID PMC2556103.
