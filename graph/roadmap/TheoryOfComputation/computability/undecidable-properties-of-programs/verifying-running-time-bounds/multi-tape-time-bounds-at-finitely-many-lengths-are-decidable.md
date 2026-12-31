# Verifying multi-tape time bounds at finitely many input lengths is decidable

Let $N \in \mathbb{N}$ and let $b_0, \dots, b_N$ be natural numbers. The following problem about deterministic multi-tape Turing machines, in the model and with the encoding of [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md), is decidable: given such a machine $M$, does $M$ halt in at most $b_k$ steps on every input of length $k$, for every $k \le N$? Here an input of length $n$ is on the cells $0, \dots, n - 1$ of the input tape, the input head starts on cell $0$, and one step is one application of the transition function.

The numbers $N, b_0, \dots, b_N$ are fixed in advance, and only $M$ is given. Its states, its alphabets and its number of work tapes are arbitrary, so the finitely many inputs to test depend on $M$ through its input alphabet.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

- [Searching a computable list with a computable test is computable](../../decidable-and-recognizable-predicates/computable-list-any.md): the list holds the inputs of $M$ of length at most $N$, and the search looks for one of length $k$ on which $M$, simulated from its code, has not halted after $b_k$ steps.
- [Multi-stack decidable predicates are exactly the computable predicates](../../decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Computable predicates are decidable by multi-tape machines](../../../equivalence-of-models/tm2-decidable-implies-multi-tape-decidab.md): the machine given there writes its answer on an output tape, where the decider here accepts or rejects.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering and printed pages of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): the first step of the algorithm in the proof of Lemma 3.1 (p. 5), which tests the lengths up to $n_0$, and Section 2, "Decidability" (p. 4), where a described algorithm stands for the multi-tape decider.
