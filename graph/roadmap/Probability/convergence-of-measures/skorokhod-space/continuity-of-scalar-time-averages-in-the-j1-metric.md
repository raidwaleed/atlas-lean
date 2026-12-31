# Continuity of scalar time averages in the J1 metric

Let $(E,r)$ be a metric space, $T>0$ and $f:E\to\mathbb R$ bounded and
continuous. For $0\le t<t+h\le T$, the map

$$
D([0,T],E)\longrightarrow\mathbb R,\qquad
x\longmapsto \int_0^1 f(x(t+hu))\,du
$$

is continuous for the J1 metric on càdlàg paths. The integral uses Lebesgue
measure on $[0,1]$. Neither separability of $E$ nor continuity of $x$ at
$t$ is assumed.

## Depends on

- [Separation by a finite real distance](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)
- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)
- [The J1 metric on càdlàg paths in a metric space](j1-metric-on-cadlag-paths.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The measure restricted to a subset](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Second-countable topological space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Strongly measurable function](../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/strongly-measurable.md)
- [The neighbourhood filter of a point](../../../Topology/topological-spaces/neighbourhood-filters-and-limits/the-neighbourhood-filter-of-a-point.md)
- [Countably generated filters](../../../Order/filters/filter-bases/countably-generated-filters/countably-generated-filters.md)
- [The epsilon-delta test for continuity at a point](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/the-epsilon-delta-test-for-continuity-at-a-point.md)
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)
- [Matching a fixed time under a J1 perturbation](matching-a-fixed-time-under-a-j1-perturbation.md): at a continuity point $v$ of $x$, match $y(v)$ with $x(s)$ for $s$ close to $v$.
- [Continuity of the ring operations in the order topology](../../../Topology/topological-rings-fields/the-order-topology-makes-a-linearly-ordered-fiel/continuity-of-the-ring-operations-in-the-order-t.md)
- [The composite of two continuous maps is continuous](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-maps-composite-continuous.md)
- [A càdlàg path has at most countably many discontinuities](countable-discontinuities-of-cadlag-paths.md): the map $u\mapsto t+hu$ is injective, so the exceptional parameters are countable.
- [Lebesgue measure of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md)
- [Countable sets for measures vanishing on singletons](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/countable-null.md)
- [Strong measurability from continuity off a countable set](../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/strong-measurability-from-continuity-off-a-countable-set.md)
- [Constant functions are integrable on a finite measure space](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [Integrability on a finite-measure set from an almost everywhere bound](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/integrability-on-a-finite-measure-set-from-a-bound.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [When powers in an ordered field tend to zero](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-pow-at-top-nhds-zero-iff.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): apply along the neighbourhood filter of the limiting path with a constant bound.

## Expansion

For each path, check strong measurability in the integration variable.
For convergence at a fixed path, exclude only the times of discontinuity
of that path, not the jumps of every approximating path.

## Sources

Derived by matching nearby times and applying dominated convergence.
