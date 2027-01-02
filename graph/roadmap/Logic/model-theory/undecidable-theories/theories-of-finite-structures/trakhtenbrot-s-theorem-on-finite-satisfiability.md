# Trakhtenbrot's theorem on finite satisfiability

**Theorem (Trakhtenbrot).** No multi-stack machine decides whether a first-order sentence with equality over a finite vocabulary has a model with a finite nonempty domain. This holds already for the fixed language with equality and one binary relation symbol $E$, with no constants or function symbols. The interpretation of $E$ is unrestricted.

Use a structural coding by natural numbers with computable encoding, recognition of sentence codes and decoding. In the general problem the finite vocabulary is part of the input. The decision must be correct on sentence codes; other answers are immaterial.

## Depends on

- [Interpreting a first-order language](../../first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The theory of all finite graphs is hereditarily undecidable](theory-of-all-finite-graphs/theory-of-all-finite-graphs-is-hereditarily-undecidable.md)
- [Hereditarily undecidable theories of classes of structures](interpretability-and-hereditary-undecidability.md), for the interpretability ordering
- [Uniform interpretability with parameters](theory-of-all-finite-graphs/uniform-interpretability-with-parameters.md), here with the identity interpretation and no parameters
- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md), for symmetry and irreflexivity of adjacency
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Closure under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md), for passing from a finite countermodel to failure of finite graph validity

## Expansion

- Check the vocabulary and nonempty-domain conventions in the cited statement of Trakhtenbrot's theorem, distinguishing unrestricted binary relations from simple graphs.

## Sources

- For Trakhtenbrot's theorem: E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, doi:10.1007/978-3-642-59207-2, Theorem 2.1.30 (not read; unverified).
- For the stronger finite-graph result used to obtain the binary-relation case: R. Willard, *Hereditary undecidability of some theories of finite structures*, Journal of Symbolic Logic **59**(4):1254–1262, 1994, doi:10.2307/2275703, Section 1 (not read; unverified), citing I. A. Lavrov, *Effective inseparability of the sets of identically true formulae and finitely refutable formulae for certain elementary theories* (Russian), Algebra i Logika **2**(1):5–18, 1963 (not read; unverified).
