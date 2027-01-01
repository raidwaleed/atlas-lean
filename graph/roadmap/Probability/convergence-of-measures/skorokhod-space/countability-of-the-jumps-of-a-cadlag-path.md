# Countability of the jumps of a càdlàg path

For every real càdlàg function $x$ on $[0,\infty)$ the set

$$
J(x)=\{t>0:x(t-)\ne x(t)\}
$$

is at most countable.

## Depends on

- [Càdlàg paths on a compact interval](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md): use the path condition on every compact time interval.
- [The strict left limit](../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)

## Proof depends on

- [Positive integer multiples in the real line](../../../SetTheory/number-systems/archimedean-property-of-the-real-line/archimedean-positive-multiples.md): choose $j\ge1$ with $j|x(t)-x(t-)|>1$.
- [Natural-valued floor and ceiling](../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md): select the dyadic cell containing a given time.
- [When powers in an ordered field tend to zero](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-pow-at-top-nhds-zero-iff.md): the mesh $(1/2)^n$ tends to zero.
- [Càdlàg functions tend to their strict left limits](cadlag-strict-left-limit.md)
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md): control a later jump by the distances of its two values from the earlier right-hand value.
- [Finite products of countable types are countable](../../../SetTheory/sets-functions-relations/countable-sets/countable-finite-product.md): the jump threshold, grid level and cell index form a triple of natural numbers.

## Expansion

For a jump larger than $1/j$, choose a fine enough half-open dyadic cell that no later jump in that cell exceeds $1/j$. Formalize the resulting injection into triples.

## Related results

- [A càdlàg path in a metric space has at most countably many discontinuities](countable-discontinuities-of-cadlag-paths.md): the compact-interval result for paths in a metric space.

## Sources

Derived from right continuity and the existence of left limits.
