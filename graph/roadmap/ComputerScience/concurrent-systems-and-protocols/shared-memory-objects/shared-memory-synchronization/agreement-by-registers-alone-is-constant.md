# Two processes that always agree through registers have only one possible decision

Consider two deterministic processes that communicate through atomic registers. In one step a process changes only its own state, or reads one register, or writes one register, or reads all registers at once. The last kind of step is an extra power, which the [asynchronous shared-memory model](../asynchronous-shared-memory-executions/the-asynchronous-shared-memory-model.md) does not have; the statement holds with it, and so also without it. A process can always take another step, and once it has decided a value, the decision stays.

Let $C$ be a configuration such that

- in every infinite execution from $C$ each process that takes infinitely many steps decides after finitely many of them, as in [wait-free consensus](wait-free-binary-consensus.md);
- no two decisions that are made in an execution from $C$, or were made before $C$, are different.

Then there is a value $v$ such that every decision that has been made at some point of an execution from $C$ is $v$. Such decisions exist: each of the two processes decides $v$ if it takes steps alone from $C$. In an execution in which a process takes no steps, or only finitely many, this process need not decide.

## Depends on

- [The asynchronous shared-memory model](../asynchronous-shared-memory-executions/the-asynchronous-shared-memory-model.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md), for the condition on progress

## Proof depends on

None.

## Related results

- [Registers have consensus number one](../registers-have-consensus-number-one.md), which follows: with the inputs $0$ and $1$ the two executions in which only one process takes steps have different decisions

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- M. Herlihy, "Wait-free synchronization", *ACM Transactions on Programming Languages and Systems* 13(1):124–149, 1991, Theorem 2 (not read; unverified), for the valency argument.

The statement in this form and its proof are derived here.
