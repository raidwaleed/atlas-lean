# Undecidable coverability with a separate query start

The input consists of a [cover-WSTS](cover-monotonicity-at-a-distinguished-initial-state.md) with distinguished initial state $x_0$ and two states $s$ and $t$. The system is given effectively, with programs deciding the order and listing the finite set of successors of each state. Write $\to^*$ for reachability by zero or more steps, ignoring labels.

There is no algorithm that decides on every such input whether $t$ is coverable from $s$, that is, whether

$$
\exists u\in X,\ s\to^*u\text{ and }t\le u,
$$

where $X$ is the state space. The query supplies $s$ independently of $x_0$. It need not equal $x_0$ or belong to its cover. Cover monotonicity is still required only on the cover of $x_0$.

## Depends on

- [Cover monotonicity at a distinguished initial state](cover-monotonicity-at-a-distinguished-initial-state.md)
- [Coverability from a state](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/can-cover.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of halting for two-counter machines started with zero counters](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Dickson's lemma for finite products](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/dickson-s-lemma.md)

## Proof sketch

The halting problem for two-counter machines that start with both counters at zero reduces to this question. Consider machines with one halting control state, which a machine enters exactly when it halts.

*The system.* The states are the configurations of such a machine, and the transitions are its steps. Two configurations are comparable only if they have the same control state, and then they are ordered componentwise by the two counters. Add one new state $x_0$ that has no transitions and is comparable only with itself. Make $x_0$ the distinguished initial state.

*It is a cover-WSTS.* There are finitely many control states, so the order is a well-quasi-order by Dickson's lemma. Every state has finitely many successors, and they can be computed. The cover of $x_0$ is $\{x_0\}$. The only state below $x_0$ is $x_0$ itself, and it has no transition. So cover monotonicity holds because there is nothing to check.

*The query.* Let $s$ be the initial configuration of the machine, with both counters at zero. Let $t$ be the configuration with the halting control state and both counters at zero. Then $t\le u$ holds exactly when $u$ has the halting control state, whatever its counters are. So $t$ is coverable from $s$ if and only if the machine halts, and an algorithm for the coverability question would decide halting.

## Sources

- [B. Bollig, A. Finkel and A. Suresh, *Branch-well-structured transition systems and extensions*, Logical Methods in Computer Science 20(2), paper 12 (2024), arXiv:2211.15913v4, Theorem 5.10][bollig2024branch] (not read; unverified).

[bollig2024branch]: https://arxiv.org/abs/2211.15913v4
