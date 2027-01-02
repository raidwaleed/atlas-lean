# Computing the critical benefit-to-cost ratio from adjacency lists

Let $G$ be a $k$-regular simple graph on the vertices $0, \dots, N - 1$, given by one adjacency list for each vertex $x$, which contains each neighbour of $x$ exactly once and nothing else. Let a configuration mark each vertex as a cooperator or a defector, and let $S$ be the set of cooperators.

On this input and the number $k$, [the algorithm for the critical ratio](../weak-selection-for-cooperation-from-any-configur/critical-ratio-alg.md) returns the [critical benefit-to-cost ratio](../weak-selection-for-cooperation-from-any-configur/critical-ratio.md) of $S$, and it costs exactly $N (k + k^2)$. One unit is charged for each entry read when the cooperating neighbours of $x$ are counted, for each vertex $x$, and for each entry read of a neighbour's list; the pass that enumerates these neighbours, and the arithmetic, are free.

See [Weak selection for cooperation from any configuration on regular graphs](weak-selection-for-cooperation-from-any-configuration-on-regular-graphs.md) for the meaning of the critical ratio.

## Remarks

For $k \ge 1$ the number $N (k + k^2)$ of charged operations is at most $2 k^2 N$. This is not part of the formal statement.

The source's claims beyond the statement above. For $k \ge 2$, the critical ratio can be computed with $O(k^2 N)$ operations.

## Proof sketch

For each vertex $x$ the algorithm is charged for the $k$ entries of the list of $x$ and, for each neighbour of $x$, the $k$ entries of its list. This gives the number of cooperating neighbours of $x$ and the number of walks $x \sim y \sim z$ with $y$ cooperating and $z$ defecting. The sums over $x$ of these numbers, and of the products of the numbers of cooperating and defecting neighbours, determine the four averages in the definition of the critical ratio.

## Sources

- Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation probabilities for any configuration of two strategies on regular graphs", *Scientific Reports* 6 (2016), 39181, Results, "Critical benefit-to-cost ratios". <https://doi.org/10.1038/srep39181> (PMC5177945)
