# Undecidability of trace equivalence with at most two unbounded places per net

The bound is on places that can hold arbitrarily many tokens, not on the total number of places. Even a fixed pair of net structures with a varying initial register value suffices.

Consider [ordinary Petri nets](../../../place-transition-petri-nets.md) with initial markings. Each arc has weight one. Every transition carries one letter of a common finite alphabet, and labels may repeat. Use the [trace pair codes](labeled-net-pair-codes.md): a trace is the word read along any finite firing sequence from the initial marking, including the empty sequence, with no final marking requirement. A place is [unbounded](../../../boundedness-and-safeness.md) if for every $k\in\mathbb N$ some [reachable marking](../../../reachability-set-and-reachability-graph.md) puts more than $k$ tokens there.

**Theorem.** No total [multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) on binary inputs answers yes exactly for equal trace sets on all valid pairs with at most two unbounded places in each net. No particular answer is required on other inputs.

More precisely, there is a fixed [two-register program](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) with fixed start and halt labels for which even the following family admits no such decision procedure. For each $z\in\mathbb N$ take the [semi-simulation pair](two-register-semi-simulation-markings.md) for this program with initial registers $(2^z,0)$. Keep the numbering of places, transitions and letters fixed. Only the initial count in the first register place of each net varies.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Pair codes for trace and language equivalence of labeled Petri nets](labeled-net-pair-codes.md)
- [Boundedness and safeness of Petri nets](../../../boundedness-and-safeness.md)
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Two-register Minsky programs and finite-run reachability](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Reachable markings in a two-register semi-simulation](two-register-semi-simulation-markings.md)

## Proof depends on

- [A two-register program recognizing failure of marking equivalence](marking-inequivalence-by-a-two-register-program.md)
- [The trace difference of a two-register semi-simulation](trace-difference-of-a-two-register-simulation.md)
- [Marking equivalence of Petri nets](../equivalence-language-and-behavioural-properties/marking-equivalence-and-comparison-nets/marking-equivalence.md)
- [Equality of reachability sets of Petri nets is undecidable](../equivalence-language-and-behavioural-properties/marking-equivalence-is-undecidable.md) for ordinary nets
- [Recursive functions are Turing-computable](../../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Javier Esparza and Mogens Nielsen, *Decidability issues for Petri nets: a survey*, *Journal of Information Processing and Cybernetics (EIK)* 30(3), 1994, pp. 143–160, [arXiv:2411.01592v1](https://arxiv.org/abs/2411.01592v1), Section 2 and Section 4, paragraph on trace and language equivalences (not read; unverified), for the conventions and the attribution of the two-place bound to Jančar.
- The specialization to one fixed program and the proof of the promise result are derived here.
