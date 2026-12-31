# Matching a fixed time under a J1 perturbation

Let $(E,r)$ be a metric space, $T>0$ and $x,y\in D([0,T],E)$ be càdlàg
paths. Write $d$ for the J1 metric. If $d(x,y)<\delta$, then for every
$t\in[0,T]$ there is an $s\in[0,T]$ such that

$$
|s-t|<\delta,\qquad r(x(s),y(t))<\delta.
$$

For $t=0$ or $t=T$ one can always take $s=t$.

## Depends on

- [Separation by a finite real distance](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)
- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [The J1 metric on càdlàg paths in a metric space](j1-metric-on-cadlag-paths.md)

## Proof depends on

- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [J1 time changes have finite cost](finite-cost-of-j1-time-changes.md): use a time change of cost less than $\delta$, not a minimizer.

## Expansion

Take the inverse image of $t$ under the time change on the second path.
Increasing bijections of a closed interval fix its least and greatest elements.

## Sources

Derived from the definition of the time-change cost.
