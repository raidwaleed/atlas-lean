# The hierarchies by a single instance are not robust

The hierarchies $h_1$ and $h_1^r$ of the page on [consensus levels](consensus-levels-by-resources.md) are not [robust](robustness-of-wait-free-hierarchies.md), and deterministic types show this:

1. for $h_1^r$ and $n=3$: three is the level of the type $C_3$, three processes can solve wait-free binary consensus with two [two-team objects](two-team-object.md) and registers, and the level of the two-team type is $2$;
2. for $h_1$ and $n=2$: two is the level of the type $C_2$, two processes can solve wait-free binary consensus with a test-and-set object and registers, and the level of the test-and-set type is $1$.

Here $C_n$ is the [consensus object for $n$ proposals](bounded-consensus-object.md).

## Depends on

- [Consensus levels with one instance or without registers](consensus-levels-by-resources.md)
- [Robustness of wait-free hierarchies with registers](robustness-of-wait-free-hierarchies.md)
- [The two-team object type](two-team-object.md)
- [The consensus object for n proposals has consensus number n](bounded-consensus-object.md)
- [A single test-and-set object without registers has level one](test-and-set-without-registers.md), for the test-and-set type and its level

## Proof depends on

- [Two-team objects solve consensus for any number of processes](two-team-objects-solve-consensus.md)
- [One two-team object does not solve three-process consensus](one-two-team-object-does-not-solve-three-process-consensus.md)
- [A single test-and-set object without registers has level one](test-and-set-without-registers.md)
- [Two-process consensus protocol from test-and-set](../../consensus-agreement-and-leader-election/consensus-from-test-and-set/step.md), one test-and-set bit and two registers
- [Safety of test-and-set consensus](../../consensus-agreement-and-leader-election/consensus-from-test-and-set/safety.md)
- [Wait-free termination of test-and-set consensus](../../consensus-agreement-and-leader-election/consensus-from-test-and-set/decision-is-some-of-three-le-count.md)

## Related results

- [Nontrivial read-modify-write registers solve two-process consensus](../nontrivial-read-modify-write-registers-solve.md), which contains the protocol from test-and-set as a case

## Expansion

Compare the two statements with the results on these hierarchies in the article cited below, which uses other types.

## Sources

- P. Jayanti, "Robust Wait-Free Hierarchies", *Journal of the ACM* 44(4):592–614, 1997, [doi:10.1145/263867.263888](https://doi.org/10.1145/263867.263888), Sections 2–5 (not read; unverified), for the question of robustness of these hierarchies.

The statement in this form and its proof are derived here.
