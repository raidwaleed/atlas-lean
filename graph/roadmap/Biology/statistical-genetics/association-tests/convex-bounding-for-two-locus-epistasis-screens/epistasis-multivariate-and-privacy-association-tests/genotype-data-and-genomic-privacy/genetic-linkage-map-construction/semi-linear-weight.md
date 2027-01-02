# Semi-linear edge weights for a marker order

Let $V$ be a set of $n \ge 0$ markers, and let the bijection $r \colon V \to \{1, \dots, n\}$ give the position of each marker. Let $w$ assign a real number $w(\{u,v\})$ to every unordered pair of markers $u, v$, where $u = v$ is allowed. The weight $w$ is called *semi-linear* for the order $r$ when

$$
w(\{i,j\}) \le w(\{a,b\}) \qquad\text{for all markers } a, i, j, b \text{ with } r(a) \le r(i) < r(j) \le r(b).
$$

In words, a pair of different markers weighs no more than any pair whose span on the chromosome encloses it. The values $w(\{u,u\})$ do not matter.

See [Optimal marker order for semi-linear weights](semi-linear-weights-and-the-minimum-spanning-tree-marker-order.md) for what the condition gives, and [Semi-linear weights from recombination probabilities](semi-linear-weights-from-recombination-probabilities.md) for examples from genetics.

## Sources

- Y. Wu, P. R. Bhat, T. J. Close, S. Lonardi, "Efficient and accurate construction of genetic linkage maps from the minimum spanning tree of a graph", PLoS Genetics 4(10) (2008) e1000212, Materials and Methods (genotyping data and objective functions; ordering markers), <https://doi.org/10.1371/journal.pgen.1000212>, PMCID PMC2556103.
