# Satisfiability of temporally safe HyperLTL is co-r.e.

Each formula is over a finite set of atomic propositions taken from a fixed countably infinite supply, and this set is given as part of the input. Instances, each a formula together with its set of atomic propositions, are coded as natural numbers by a coding computable in both directions, and the computability notions below refer to these codes.

**Theorem (Beutner, Carral, Finkbeiner, Hofmann and Krötzsch).** The set of closed [temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md) that some nonempty set of traces [satisfies](../hyperltl.md) is [co-recognizable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md): its complement within the closed temporal safety HyperLTL formulas is [recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/recursively-enumerable-predicates.md).

## Depends on

- [HyperLTL](../hyperltl.md)
- [Temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Recursively enumerable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/recursively-enumerable-predicates.md)

## Proof depends on

- [Equisatisfiable first-order sentences for temporally safe HyperLTL](first-order-sentences-for-temporally-safe-hyperltl.md)

## Expansion

A good expansion adds a page for the co-recursive enumerability of the set of satisfiable first-order sentences, which the proof uses and which the source attributes to Gödel's completeness theorem, its reference [25] (not read; unverified), together with the passage from two-sorted to one-sorted sentences, which the source states without a citation (p. 6); the existing page on the [soundness and completeness of first-order natural deduction](../../../first-order-logic/g-del-s-completeness-theorem/provable-iff-models.md) is its starting point.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, *Deciding hyperproperties combined with functional specifications*, 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022), ACM, 2022, Article 56, doi:10.1145/3531130.3533369 (not read; unverified), read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1> (CC BY 4.0): §3.2, Proposition 3.9 and its proof, p. 6, with Appendix A, p. 15 of the arXiv PDF. The source fixes a finite set of atomic propositions (p. 3), while its proof of Lemma 3.10 (p. 15) uses one proposition for each state and each tape symbol of the machine; the page follows the proof, with propositions from a countably infinite supply.
