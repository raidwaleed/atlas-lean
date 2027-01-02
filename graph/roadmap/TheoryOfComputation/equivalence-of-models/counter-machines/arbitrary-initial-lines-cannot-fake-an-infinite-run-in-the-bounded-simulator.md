# Arbitrary initial lines cannot fake an infinite run in the bounded simulator

A deterministic counter machine has finitely many lines and $k$ counters with values in
$\mathbb N$. Each line halts, increments a counter and goes to a specified line, or tests
a counter. A test goes to one specified line without change if the counter is zero, and
otherwise subtracts one and goes to its positive-branch target. The two targets may coincide.
A run ends at a halt.

A configuration consists of any line and any values of the $k$ counters. It need not be
reachable from a designated initial configuration.

Let $M$ be a deterministic two-counter machine with start line $s$ and let $S(M)$ be the
[four-counter simulator](a-four-counter-machine-for-successively-longer-bounded-runs.md)
with reset line $R$. From every configuration of $S(M)$, including one inside a reset
routine or a simulated instruction, the run halts or reaches $R$ in finitely many steps.
Every infinite run visits $R$ infinitely often. The following are equivalent:

1. There is a configuration of $S(M)$ from which the run is infinite.
2. The run of $M$ from $(s,0,0)$ is infinite.

In particular, **no algorithm decides**, given a deterministic machine with four counters,
whether there is a configuration from which its run is infinite. Programs are given by
finite instruction tables with a fixed effective encoding.

## Depends on

- [Two-register Minsky programs and finite-run reachability](two-register-minsky-programs-and-reachability.md)
- [A four-counter machine for successively longer bounded runs](a-four-counter-machine-for-successively-longer-bounded-runs.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](two-counter-machines-are-universal.md), for undecidability of halting with both counters initially zero
- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../computability/decidable-and-recognizable-predicates/not.md)

## Expansion

Account for every internal line before the first full reset, without assuming that the
initial counter values encode a source configuration reached from zero. A strengthening
to two counters would require a separate argument and a precise source location.

## Sources

- The result is derived here.
