# Evaluation maps on the Skorokhod space

Let $(E,r)$ be a metric space and $T>0$. Let $D([0,T],E)$ be the set of paths $x:[0,T]\to E$ that are right-continuous on $[0,T)$ and have left limits in $E$ on $(0,T]$, let $\Lambda_T$ be the set of increasing homeomorphisms of $[0,T]$, and put

$$
d(x,y)=\inf_{\lambda\in\Lambda_T}\max\Bigl(\sup_{t\in[0,T]}|\lambda(t)-t|,\ \sup_{t\in[0,T]}r\bigl(x(t),y(\lambda(t))\bigr)\Bigr),\qquad x,y\in D([0,T],E).
$$

Give $D([0,T],E)$ the topology of the metric $d$ and its Borel $\sigma$-algebra, and for $t\in[0,T]$ let $\pi_t(x)=x(t)$.

1. The maps $\pi_0$ and $\pi_T$ are continuous.
2. For $0 < t < T$, the map $\pi_t$ is continuous at $x$ if and only if the path $x$ is continuous at $t$.
3. For every $t\in[0,T]$, $\pi_t$ is Borel measurable from $D([0,T],E)$ to $E$.

## Depends on

- [The J1 metric on càdlàg paths in a metric space](j1-metric-on-cadlag-paths.md)
- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)
- [Separation by a finite real distance](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [The strict left limit](../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)

## Proof depends on

- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The measure restricted to a subset](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [A càdlàg path has at most countably many discontinuities](countable-discontinuities-of-cadlag-paths.md)
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Matching a fixed time under a J1 perturbation](matching-a-fixed-time-under-a-j1-perturbation.md): in item 1 this gives $r(x(t),y(t))\le d(x,y)$ at each endpoint. In item 2 use continuity of $x$ at the time being matched.
- [The epsilon-delta test for continuity at a point](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/the-epsilon-delta-test-for-continuity-at-a-point.md)
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)
- [Symmetry of the J1 distance for metric-valued paths](j1-symmetry-for-metric-valued-paths.md)
- [Moving one observation time by a J1 time change](moving-one-observation-time-by-a-j1-time-change.md): in item 2, continuity of evaluation forces the same continuity bound for the path.
- [Continuity of scalar time averages in the J1 metric](continuity-of-scalar-time-averages-in-the-j1-metric.md): for item 3 shrink the averaging interval from the right.
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Continuity of the ring operations in the order topology](../../../Topology/topological-rings-fields/the-order-topology-makes-a-linearly-ordered-fiel/continuity-of-the-ring-operations-in-the-order-t.md)
- [When powers in an ordered field tend to zero](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-pow-at-top-nhds-zero-iff.md)
- [The distance to a set is 1-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Gluing across the boundary of a set](../../../Topology/topological-spaces/continuity-of-piecewise-defined-functions/gluing-across-the-boundary-of-a-set.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [The distance to a nonempty set vanishes exactly on its closure](../../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md)
- [Testing measurability by preimages of closed sets](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/testing-measurability-by-preimages-of-closed-sets.md)
- [Lebesgue measure of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md)
- [Constant functions are integrable on a finite measure space](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [Integral of a constant](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Expansion

Check the real-valued case on $[0,1]$ against Theorem 12.5 of the source
below. For item 3 use a separate scalar test for each nonempty closed
set $F$, namely the distance to $F$ truncated at one. For $t<T$, average
the test over intervals of length $(T-t)2^{-n}$ starting at $t$. At $T$
use item 1 instead. No countable family of tests on $E$ is needed.

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Theorem 12.5, for real paths on $[0,1]$ (not read; unverified). The form for paths in a metric space on $[0,T]$ is derived here.
