# Uniform tolerant testing from a common query bound

Use [two-sided nonuniform graph testers](testable-graph-property.md). Fix a function
$q:(0,\infty)\to\mathbb N$. Consider all isomorphism-closed properties $\mathcal P$ of finite
simple graphs with the following bound: for every integer $n\ge 1$ and every $\delta>0$ there is
a randomized tester making at most $q(\delta)$ adjacency queries, accepting members with
probability at least $2/3$ and rejecting $\delta$-far graphs with probability at least $2/3$.

Fix $0\le a<b\le 1$. A tolerant test for $\mathcal P$ on $n$ vertices must accept with probability
at least $2/3$ if some member on the same vertex set differs in at most $a n^2$ unordered pairs,
and reject with probability at least $2/3$ if every such member differs in at least $b n^2$ pairs.
There is no requirement between these thresholds. If there is no member at size $n$, the test
must reject every input with probability at least $2/3$.

Suppose the [distance-estimation conclusion](testable-properties-admit-distance-estimation.md)
holds separately for every property in this class at the gap $(a,b)$: each has a finite tolerant
query bound independent of $n$. Then there is **one** integer $Q(q,a,b)$ such that for every
property in the class and every $n\ge 1$ there is a tolerant test making at most $Q(q,a,b)$
adjacency queries on every run. The test itself may depend on the property, $n$, $a$ and $b$.
Neither the tests nor their bounds need to be computable from the parameters.

## Depends on

- [Testable graph properties with two-sided error](testable-graph-property.md)
- [Testable graph properties have constant-query distance estimation](testable-properties-admit-distance-estimation.md), for the individual bound assumed at the fixed gap.

## Proof depends on

- [Simple graphs](../../../../GraphTheory/graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md) and [the number of two-element subsets](../../../../SetTheory/finite-sets/card-powerset-card.md), for the cost of reading an entire graph.
- [Choice for indexed families of sets](../../../../SetTheory/sets-functions-relations/axiom-of-choice/choice-for-indexed-families.md), for a family of witnesses indexed by query budgets.

## Sources

- The transfer from individual to common bounds is our argument. The nonuniform convention is that of the [testability definition](testable-graph-property.md).
- N. Alon, E. Fischer, I. Newman and A. Shapira, *A combinatorial characterization of the testable graph properties: it's all about regularity*, SIAM J. Comput. **39** (2009), 143–167, authors' full version, §6, Theorem 3 (not read; unverified), for the individual distance-estimation statement, not the uniform transfer.
- E. Fischer and I. Newman, *Testing versus estimation of graph properties*, SIAM J. Comput. **37** (2007), 482–501 (not read; unverified), for the underlying testing and estimation problem.
