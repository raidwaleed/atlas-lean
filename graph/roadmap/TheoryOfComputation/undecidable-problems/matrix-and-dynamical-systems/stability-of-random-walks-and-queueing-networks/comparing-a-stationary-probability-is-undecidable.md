# Comparing a stationary probability of a constrained random walk with a rational number is undecidable

There is no algorithm that decides, given a [constrained homogeneous random walk](constrained-homogeneous-random-walks-in-the-orthant.md) and a [linear Lyapunov function](uniform-linear-drift-outside-the-origin.md) $w$ for it with nonnegative integer entries, whether its [stationary distribution](stationary-distribution-under-a-linear-lyapunov-function.md) $\pi$ satisfies $\pi(0) \le 1/6$. This holds even for walks whose transition probabilities all lie in $\{0, 1/2, 1\}$.

Consequently (Gamarnik) there is no algorithm that decides, given such a walk, such a $w$ and a rational number $0 \le r \le 1$, whether $\pi(0) \le r$.

## Depends on

- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks-in-the-orthant.md)
- [Linear Lyapunov functions for constrained random walks](uniform-linear-drift-outside-the-origin.md)
- [Stationary distribution of a constrained random walk with a linear Lyapunov function](stationary-distribution-under-a-linear-lyapunov-function.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Constrained random walk of a two-counter machine](constrained-walk-of-a-two-counter-machine.md), for $\pi(0) = 1/(6 - 3 \cdot 2^{-T})$
- [Deterministic zero-test two-counter machines as machines with a halting state](zero-test-machines-as-machines-with-a-halting-state.md), for the passage to the machines used by the walk
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md), for the undecidable halting problem
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md)

## Expansion

The passage from the counter machines of [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md), which change or test one counter at a time, to the machines used by the walk has a page, listed above, for the deterministic machines of [Two-counter machines with increment, decrement and zero-test transitions](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md). It remains to check that the halting problem of the first page is stated for these deterministic machines started at $(q_0, 0, 0)$, and to compare the statement with Theorem 2 of Gamarnik's paper.

## Sources

- D. Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research 32(2) (2007), 257–265, <https://doi.org/10.1287/moor.1060.0247>, Section 5, Theorem 2, in the numbering of arXiv:math/0204268v1 (not read; unverified), for the statement with $r$ in the input.

The statement with the fixed number $1/6$ is derived here.
