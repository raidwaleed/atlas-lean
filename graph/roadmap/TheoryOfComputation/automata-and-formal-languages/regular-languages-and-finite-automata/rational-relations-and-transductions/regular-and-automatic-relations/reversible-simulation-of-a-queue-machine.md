# Reversible Turing machines simulate queue machines

There is an algorithm that, given a [queue machine](../../../../../ComputerScience/process-calculi/session-types/queue-machine.md) $M$ with the queue alphabet $\Gamma$ and the initial state $s$, and a nonempty
word $v \in \Gamma^*$, computes a deterministic Turing machine $T$, in the model of
[reversible Turing machines and their configuration graphs](reversible-machine-configurations.md), such that:

1. $T$ is reversible and well-founded;
2. the run of $T$ from the blank tape reaches a final state if and only if $M$ reaches the empty queue from the configuration $(s, v)$;
3. if $M$ does not reach the empty queue from $(s, v)$, the run of $T$ from the blank tape is infinite.

The conditions in 1 are about all configurations of $T$ and not only about those that occur in the simulation.

## Depends on

- [Queue machines](../../../../../ComputerScience/process-calculi/session-types/queue-machine.md)
- [Reversible Turing machines and their configuration graphs](reversible-machine-configurations.md)

## Proof depends on

None.

## Expansion

The machine $T$ writes the queue on its tape. A letter that leaves the queue is not erased: it is replaced by a letter that records it
together with the state of $M$ at this step, so that every step of $T$ can be undone. The statement and its proof are derived here; no further
steps need pages.

## Sources

- C. H. Bennett, "Logical reversibility of computation", *IBM Journal of Research and Development* 17(6), 1973, 525–532,
  doi:[10.1147/rd.176.0525](https://doi.org/10.1147/rd.176.0525) (not read; unverified): background, for simulations that keep a history.
- The statement in this form and its proof are derived here.
