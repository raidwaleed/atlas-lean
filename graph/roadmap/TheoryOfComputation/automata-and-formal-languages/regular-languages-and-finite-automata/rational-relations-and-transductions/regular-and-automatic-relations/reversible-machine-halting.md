# Halting of deterministic reversible Turing machines is undecidable

There is no algorithm that, given a deterministic reversible Turing machine, decides whether
its run from the blank tape on empty input halts. Reversibility requires at most one incoming
edge at every configuration; the machine need not be well-founded.

## Depends on

- [Reversible Turing machines and their configuration graphs](reversible-machine-configurations.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reversible Turing machines simulate queue machines](reversible-simulation-of-a-queue-machine.md)
- [Queue machines simulate Turing-machine acceptance](../../../../../ComputerScience/process-calculi/session-types/asynchronous-session-subtyping/queue-machine-simulation-of-turing-machines.md)
- [Queue-machine acceptance](../../../../../ComputerScience/process-calculi/session-types/asynchronous-session-subtyping/queue-machine-acceptance.md), for the Turing-machine model and the acceptance convention of the simulation
- [The halting problem for single-tape machines is undecidable](../../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The effective reversible simulation has a page, listed first above: it starts from a queue machine and reads the start word from its own
transition table, so it runs from the blank tape. It preserves halting and divergence, and its machines are reversible on all
configurations, and even well-founded. No further steps need pages. It remains to compare this route with the one by Lecerf that the
source refers to.

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §4.1, Proposition 4.1, p. 7 (attributed there to Lecerf), and Appendix A, p. 16, opening of the proof of Lemma 4.2 (empty input).
