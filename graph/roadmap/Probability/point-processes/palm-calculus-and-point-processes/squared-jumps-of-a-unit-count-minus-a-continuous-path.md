# Squared jumps of a unit count minus a continuous path

Let $n:[0,\infty)\to\mathbb N$ be nondecreasing and càdlàg with $n(0)=0$
and jumps of size one. Let $a:[0,\infty)\to\mathbb R$ be continuous.
For $x=n-a$ and $s>0$ write $\Delta x(s)=x(s)-x(s-)$. Then
$\Delta x(s)=\Delta n(s)\in\{0,1\}$ and for every $t\ge0$,

$$
\sum_{0<s\le t}(\Delta x(s))^2=n(t).
$$

Only finitely many terms on each such interval are nonzero.

## Depends on

- [Càdlàg functions tend to their strict left limits](../../convergence-of-measures/skorokhod-space/cadlag-strict-left-limit.md)
- [The strict left limit](../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Continuity of the real ring operations](../../../Topology/topological-rings-fields/the-real-numbers-form-a-topological-ring/continuity-of-the-real-ring-operations.md)
- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)
- [Existence of infima in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-infimum-existence.md)

## Expansion

Match each positive integer level through $n(t)$ with its first arrival
time. Include a level first reached at the right endpoint.

## Sources

Derived by counting the levels reached by the integer-valued path.
