# Satisfiability of temporally safe HyperLTL is co-r.e.-hard for one globally operator

Each formula is over a finite set of atomic propositions taken from a fixed countably infinite supply, and this set is given as part of the input. Instances, each a formula together with its set of atomic propositions, are coded as natural numbers by a coding computable in both directions, and the computability notions below refer to these codes.

**Theorem (Beutner, Carral, Finkbeiner, Hofmann and Krötzsch).** Satisfiability by a nonempty set of traces is co-r.e.-hard already for closed HyperLTL formulas in the fragment [$\forall\exists^*.\,G(X^*)$](temporal-safety-hyperltl-formulas.md), that is, of the form $\forall\pi_1 \exists\pi_2 \dots \exists\pi_m.\,(G\phi) \wedge \phi'$ with $\phi$ built from trace-indexed atomic propositions by the Boolean connectives and the next operator $X$, and $\phi'$ built from them by the Boolean connectives alone. The complement of every [recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/recursively-enumerable-predicates.md) set [many-one reduces](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md) to the set of such formulas that some nonempty set of traces [satisfies](../hyperltl.md).

## Depends on

- [HyperLTL](../hyperltl.md)
- [Temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [Recursively enumerable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/recursively-enumerable-predicates.md)

## Proof depends on

- [Every recognizable predicate many-one reduces to the halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Expansion

A good expansion adds two pages that the source's proof uses (Lemma 3.10 and Appendix A): the co-r.e.-hardness of the non-termination of deterministic Turing machines started on the blank tape, and the encoding of their configurations on traces.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, *Deciding hyperproperties combined with functional specifications*, 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022), ACM, 2022, Article 56, doi:10.1145/3531130.3533369 (not read; unverified), read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1> (CC BY 4.0): §3.2, Lemma 3.10, p. 6, and its proof in Appendix A, pp. 15–16 of the arXiv PDF. The source fixes a finite set of atomic propositions (p. 3), while its proof of Lemma 3.10 (p. 15) uses one proposition for each state and each tape symbol of the machine; the page follows the proof, with propositions from a countably infinite supply.
