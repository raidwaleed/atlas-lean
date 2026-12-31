# Deterministic zero-test two-counter machines as machines with a halting state

There is an algorithm that, given a deterministic [two-counter machine with increment, decrement and zero-test transitions](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md) $\mathcal M = (Q, q_0, \delta)$, computes an integer $m \ge 2$ and a [two-counter machine with a halting state](two-counter-machines-with-a-halting-state.md) $\mathcal M'$ with states $1, \dots, m$ such that $\mathcal M'$ halts (its halting time is finite) if and only if $\mathcal M$ halts (its computation from $(q_0, 0, 0)$ is finite).

Moreover, if $q_0$ has an outgoing transition, the states of $\mathcal M$ with an outgoing transition can be numbered $1, \dots, m - 1$ with $q_0$ numbered $1$, so that the run of $\mathcal M'$ is the computation of $\mathcal M$ with each state replaced by its number, and every state without outgoing transition by $m$; the halting time of $\mathcal M'$ is then the length of the finite computation of $\mathcal M$, and infinite if that computation is infinite.

## Depends on

- [Two-counter machines with increment, decrement and zero-test transitions](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md)
- [Two-counter machines with a halting state](two-counter-machines-with-a-halting-state.md)

## Proof depends on

None.

## Expansion

Nothing remains to split off: the page stays planned as an own result, whose proof translates each transition of $\mathcal M$ into the next-state and counter-change functions of $\mathcal M'$.

## Sources

- M. Ummels and D. Wojtczak, *The complexity of Nash equilibria in stochastic multiplayer games*, Logical Methods in Computer Science 7(3), paper 20, 2011, doi:[10.2168/LMCS-7(3:20)2011](https://doi.org/10.2168/LMCS-7(3:20)2011), Section 4.3 (not read; unverified), for deterministic two-counter machines.

The statement and its proof are derived here.
