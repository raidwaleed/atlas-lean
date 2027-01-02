# Cutting a time step at a prescribed time

Fix a time step of duration $r\ge 0$ from a state $p$ in a closed-invariant
hybrid automaton. Fix its realization by stationary steps of duration zero,
positive-duration flow arcs and finitely many concatenations. Write $z(u)$
for its state at elapsed time $u\in[0,r]$, using the common endpoint at a
join.

For every $u\in[0,r]$, the part of this realization through time $u$ is a
legal time step of duration $u$ from $p$ to $z(u)$. This includes $u=0$ and
$u=r$. An omitted dwell is not a time step for purposes of this assertion.

## Depends on

- [Hybrid automata and their executions](hybrid-automata-and-their-executions.md): the time-step rules, including concatenation at a common state.
- [Closed order intervals](../../../../Order/intervals-and-graded-orders/intervals-as-sets/closed-order-intervals/closed-order-intervals.md)

## Proof depends on

- [Both endpoints of a time step satisfy the invariant](endpoint-mem.md): the initial state admits the stationary step when $u=0$.
- [Continuity on a set passes to subsets](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuity-on-a-set-passes-to-subsets.md): restrict a positive arc to $[0,u]$.
- [A derivative within a set persists on subsets](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-within-a-set-persists-on-subsets.md): at every $0<s<u$ keep the same permitted velocity, now differentiating within $[0,u]$.
- [Every nonempty set of natural numbers has a least element](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-ordering-naturals.md): if a cut could fail, choose a failing realization with the fewest concatenations.
- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md): induct on the number of concatenations in the chosen realization.

## Expansion

Keep the chosen arcs when describing the state at the cut. Two time steps
with the same endpoints and duration need not follow the same path.

## Sources

Derived from the [time-step rules](hybrid-automata-and-their-executions.md).
