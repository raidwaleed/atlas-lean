# Optimal marker order for semi-linear weights

Let $V$ be a set of $n \ge 0$ markers, and let the bijection $r \colon V \to \{1, \dots, n\}$ give the position of each marker in the true order. Let $w$ assign a real weight to every unordered pair of markers, and suppose that $w$ is [semi-linear](semi-linear-weight.md) for $r$: $w(\{i,j\}) \le w(\{a,b\})$ whenever $r(a) \le r(i) < r(j) \le r(b)$.

For a bijection $s \colon V \to \{1, \dots, n\}$, let $P_s$ be the path through the markers in the order $s$. It is the graph on $V$ in which two markers are adjacent when their positions under $s$ differ by $1$. The weight of a graph on $V$ is the sum of $w$ over its edges, and the [minimum spanning trees](../../../../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/is-minimum-spanning-tree-iff.md) below are those of the complete graph on $V$ with weights $w$.

**Theorem.**

1. The path $P_r$ in the true order has weight at most that of $P_s$ for every bijection $s$. So, for $n \ge 1$, it is a Hamiltonian path of least weight in the complete graph.
2. If there is exactly one minimum spanning tree, then it is $P_r$.

No sign or strict inequality is assumed for the weights. For $n = 0$ the first clause is trivial, and the second says nothing because there is no spanning tree.

See [Minimum spanning tree in a semi-linear marker order](minimum-spanning-tree-in-a-semi-linear-marker-order.md) for the case where minimum spanning trees may tie, [Recovering a marker order by Prim's algorithm](recovering-a-marker-order-by-prims-algorithm.md) for the computation of the path, and [Semi-linear weights from recombination probabilities](semi-linear-weights-from-recombination-probabilities.md) for the weights used in genetics.

## Remarks

The source's claims beyond the statement above. If the minimum spanning tree is unique, it is $P_r$, so any MST algorithm that runs in polynomial time (e.g. Prim's) recovers the true order, up to reversal, in polynomial time. The restrictions to algorithms that run in polynomial time and to the order up to reversal are added here: the only orders with the path $P_r$ are $r$ and its reversal, and reading the order off the path takes $O(n^2)$ further steps. For Prim's algorithm a machine is assumed here that reads, writes, compares and adds single weights, numbers and references in one step; the reason, also added here, is that [the counts of its operations](recovering-a-marker-order-by-prims-algorithm.md) are bounded by a polynomial in $n$.

## Proof sketch

(outline; not compared with the source's proof)

For $n \ge 1$, this [exchange argument](minimum-spanning-tree-in-a-semi-linear-marker-order.md) shows the path of adjacent pairs is a minimum spanning tree, and a fortiori a minimum Hamiltonian path (a Hamiltonian path is a spanning tree). When the MST is unique it must equal this path.

## Sources

- Y. Wu, P. R. Bhat, T. J. Close, S. Lonardi, "Efficient and accurate construction of genetic linkage maps from the minimum spanning tree of a graph", PLoS Genetics 4(10) (2008) e1000212, Materials and Methods (genotyping data and objective functions; ordering markers) and Lemma 1 of Supplementary Text S1, <https://doi.org/10.1371/journal.pgen.1000212>, PMCID PMC2556103.
