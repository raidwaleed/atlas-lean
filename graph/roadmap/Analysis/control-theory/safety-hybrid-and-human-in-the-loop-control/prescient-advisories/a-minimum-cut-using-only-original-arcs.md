# A minimum cut using only original arcs

Let $V$ be a finite set of vertices and $E$ a finite set of directed arcs between them,
with nonnegative real weights $w(e)$. Call a vertex a source if no arc enters it and
a terminal if no arc leaves it. These tests count arcs of weight zero.

Adjoin two distinct new vertices $s,t$, an arc from $s$ to each source and an arc
from each terminal to $t$. Give each new arc weight strictly greater than
$W=\sum_{e\in E}w(e)$. A cut is a set of vertices containing $s$ but not $t$;
its capacity is the sum of the weights of all arcs leaving the set.

There exists a minimum-capacity cut whose leaving arcs all belong to $E$ if and only
if no vertex of $V$ is both a source and a terminal. An empty set of leaving arcs is allowed.

## Depends on

- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Source–sink cut](../../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/is-stcut.md)
- [Cut capacity](../../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/cut-capacity.md), with capacities summed for each ordered pair of endpoints.
- [Endpoint-pair aggregation of an arc function](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/aggregate.md)

## Proof depends on

- [Cut capacity of aggregated arc capacities](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/cut-capacity-aggregate-eq-sum-leaving.md), for counting the individual leaving arcs, including parallel arcs.
- [Max-flow min-cut theorem for arc networks](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/arc-max-flow-min-cut.md), for attainment of a minimum in the augmented network.
- [Comparing finite sums when the extra terms are nonnegative](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum-of-subset-of-nonneg.md), to compare a cut using only original arcs with $W$ and a cut using a new arc with the weight of that arc.

## Expansion

Determine how small a common weight on the new arcs can be if every minimizing cut must avoid them.

## Sources

The criterion is derived here for the augmentation in [mining environment assumptions by a cut](mining-environment-assumptions-by-a-cut.md).
