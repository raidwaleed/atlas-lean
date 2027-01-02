# Satisfiability of temporally safe HyperLTL is co-r.e.-complete

Whether a temporal safety HyperLTL formula is satisfied by some nonempty set of traces is a co-r.e.-complete problem: it is undecidable and, unlike general HyperLTL satisfiability, lies at the first level of the arithmetical hierarchy.

Each formula is over a finite set of atomic propositions taken from a fixed countably infinite supply, and this set is given as part of the input. Instances, each a formula together with its set of atomic propositions, are coded as natural numbers by a coding computable in both directions, and the computability notions below refer to these codes.

**Theorem (Beutner, Carral, Finkbeiner, Hofmann and Krötzsch).** The satisfiability problem for [temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md), whether a given closed temporal safety HyperLTL formula $\varphi$ is [satisfied](../hyperltl.md) by some nonempty set of traces, is co-r.e.-complete, that is, complete for the class [$\Pi^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md): it is [co-recognizable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md), and the complement of every [recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/recursively-enumerable-predicates.md) set many-one reduces to it. Hardness holds already for the fragment [$\forall\exists^*.\,G(X^*)$](temporal-safety-hyperltl-formulas.md).

## Depends on

- [HyperLTL](../hyperltl.md)
- [Temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Every recognizable predicate many-one reduces to the halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [Recursively enumerable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/recursively-enumerable-predicates.md)

## Proof depends on

- [Satisfiability of temporally safe HyperLTL is co-r.e.](satisfiability-of-temporally-safe-hyperltl-is-co-re.md)
- [Satisfiability of temporally safe HyperLTL is co-r.e.-hard for one globally operator](temporally-safe-hyperltl-satisfiability-is-co-re-hard.md)

## Remarks

The source's claims beyond the statement above. The source recalls that satisfiability of general HyperLTL is $\Sigma^1_1$-complete ([HyperLTL satisfiability is Σ¹₁-complete](../satisfiability-of-hyperltl-and-hyperctl-star/hyperltl-satisfiability-sigma-1-1/hyperltl-satisfiability-sigma-1-1-completeness.md)), crediting Fortin, Kuijer, Totzke and Zimmermann (p. 3 of the arXiv PDF). For temporal safety formulas of the form $\forall^*\exists^*.\,G$ without $X$ the problem is NEXPTIME-complete (Lemma 3.13, p. 7, and Table 1, p. 2).

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, *Deciding hyperproperties combined with functional specifications*, 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022), ACM, 2022, Article 56, doi:10.1145/3531130.3533369 (not read; unverified), read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1> (CC BY 4.0): §3.2, Theorem 3.7, Proposition 3.9 and Lemma 3.10, p. 6 of the arXiv PDF. The source fixes a finite set of atomic propositions (p. 3), while its proof of Lemma 3.10 (p. 15) uses one proposition for each state and each tape symbol of the machine; the page follows the proof, with propositions from a countably infinite supply.
