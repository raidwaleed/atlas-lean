# Two-register counter programs as two-counter machines of the walk

Consider counter-machine programs whose instructions are those of [one step of a counter machine](../../../equivalence-of-models/counter-machines/counter-step.md) and use only the registers $0$ and $1$: increment a register, decrement it if it is positive, and jump to an index $q$ if it is zero. A program of length $\ell$ halts from its initial state, with program counter $0$ and both registers $0$, if after finitely many steps its program counter is at least $\ell$.

There is an algorithm that computes from such a program $p$ a [two-counter machine of the walk](constrained-walk-of-a-two-counter-machine.md) $M_p$, with states $1,\dots,m$, initial state $1$ and halting state $m\ge2$, such that $M_p$ reaches its halting state if and only if $p$ halts from its initial state. If $\ell\ge1$, the number of steps after which $M_p$ reaches state $m$ equals the number of steps after which the program counter of $p$ first is at least $\ell$.

## Depends on

- [One step of a counter machine](../../../equivalence-of-models/counter-machines/counter-step.md)
- [Constrained random walk of a two-counter machine](constrained-walk-of-a-two-counter-machine.md), for the machines of the walk

## Proof depends on

None.

## Expansion

Compare the machines with the counter machines in Section 5 of the article of Gamarnik cited on the page on the walk of a two-counter machine.

## Sources

- The statement and its proof are derived here.
