# Balancing of deconfined global types is undecidable

No algorithm decides whether a type configuration, a regular deconfined global type together with a finite queue of pending messages, is balanced. The same holds for weak balancing. The proof encodes the non-acceptance problem of queue machines.

**Theorem (Dagnino, Giannini and Dezani-Ciancaglini).** The following problem is undecidable: given a regular global type $\mathsf{G}$ (presented by a finite system of equations) and a message queue $\mathcal{M}$, does $\vdash \mathsf{G} \parallel \mathcal{M}$ hold, that is, is the type configuration $\mathsf{G} \parallel \mathcal{M}$ balanced?

The paper states that the proof adapts to weak balancing by deleting the readability side conditions, so weak balancing is undecidable as well.

## Depends on

- [Balanced type configurations of deconfined global types](balanced-global-type-configurations.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Queue machines](queue-machine.md)
- [Encoding queue-machine configurations as deconfined global types with queues](queue-machine-global-type-encoding.md)
- [Diverging queue-machine configurations encode to balanced configurations](divergent-queue-machines-balance.md)
- [Queue-machine steps preserve balancing of the encoding](queue-steps-preserve-encoded-balance.md)
- [A balanced encoding of a queue-machine configuration has a nonempty queue](balanced-type-configurations-of-deconfined-globa/balanced-encoding-has-nonempty-queue.md)
- [Queue-machine steps preserve weak balancing of the encoding](balanced-type-configurations-of-deconfined-globa/queue-steps-preserve-encoded-weak-balance.md)
- [Queue-machine acceptance is undecidable](asynchronous-session-subtyping/queue-machine-acceptance-undecidable.md)

## Expansion

The [undecidability of queue-machine acceptance](asynchronous-session-subtyping/queue-machine-acceptance-undecidable.md) is stated for deciders that are deterministic single-tape Turing machines. A good expansion transfers it to the multi-stack deciders of the statement above, as the page on [bounded queue runs](asynchronous-session-subtyping/undecidable-bounded-queue-runs.md) also requires, and compares the statement with Corollary 5.7 and Theorem 5.3 of the source (not read; unverified).

## Sources

- Francesco Dagnino, Paola Giannini and Mariangiola Dezani-Ciancaglini, "Deconfined Global Types for Asynchronous Sessions", Logical Methods in Computer Science 19(1), Article 3, 2023, <https://doi.org/10.46298/lmcs-19(1:3)2023>; Corollary 5.7 (balancing is undecidable), Theorem 5.3 (the reduction), Definitions 5.1 and 5.2 (queue machines and acceptance) and the remark after Corollary 5.7 (weak balancing) of arXiv:2111.11984v6, <https://arxiv.org/abs/2111.11984v6>.
