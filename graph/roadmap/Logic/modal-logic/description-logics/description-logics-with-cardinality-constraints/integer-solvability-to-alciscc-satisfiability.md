# Integer solvability of polynomial equations reduces to ALCISCC++ concept satisfiability

There is an algorithm that constructs, from a polynomial $f \in \mathbb Z[x_1, \dots, x_n]$ with $n \ge 1$, a concept $E_f$ of $\mathcal{ALCISCC}^{++}$ over a finite signature such that

$$
f \text{ has a zero in } \mathbb Z^n \iff E_f^{\mathcal I} \ne \emptyset \text{ for some finite interpretation } \mathcal I .
$$

The concept $E_f$ is a conjunction of constraint expressions $\mathrm{sat}(\mathit{con})$ in which every $\mathit{con}$ is a single set or cardinality constraint, also in the nested ones, and it uses inverse roles. No terminology is given besides the concept.

So [Hilbert's tenth problem over $\mathbb Z$](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md) reduces to concept satisfiability in $\mathcal{ALCISCC}^{++}$.

## Depends on

- [The description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md)
- [Satisfiable](satisfiable.md)
- [Hilbert's tenth problem over a ring](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)

## Proof depends on

- [Integer zeros of a polynomial as solutions of a system of products in positive integers](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/integer-zeros-as-products-of-positive-integers.md)
- [The ALCISCC++ concept of a system of products](concept-of-a-system-of-products.md), for the concept $E_f$
- [A finite model of the product concept gives a solution in nonnegative integers](solutions-from-a-model-of-the-product-concept.md)
- [Finite models of the product concept from solutions in positive integers](models-of-the-product-concept-from-positive-solutions.md)

## Expansion

The construction of $E_f$, the integer zero obtained from an interpretation and the interpretation obtained from an integer zero have pages, listed above, for systems of products. It remains to compare the statement with the reduction announced before Theorem 9 in the paper of Baader, Bednarczyk and Rudolph.

The proceedings state the reduction from Hilbert's tenth problem just after Example 8, without specifying the solution domain or giving the full construction. The proof in their reference [5] starts from integer solvability. Example 8 illustrates [multiplication using inverse roles](alciscc-cardinality-product-constraints.md), whose [product identity](alciscc-product-constraints-cardinality.md) is a separate result. Addition of concept cardinalities is allowed by the Presburger syntax in Definition 1. The comparison needs a refereed source that spells out the integer-domain reduction.

## Sources

- F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints*, in ECAI 2020, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, 616–623, <https://doi.org/10.3233/FAIA200146>, §5, the paragraph before Theorem 9, p. 620 (not read; unverified), for the statement of the reduction.
- The authors' technical report [arXiv:2002.06072v1](https://arxiv.org/abs/2002.06072v1), reference [5] of the proceedings, §5, proof of Theorem 23, p. 22: consulted only to identify the source problem as integer solvability in the full proof; not a refereed source. The introduction of the proceedings, p. 617, refers to [5] for the full proofs.

The construction and its proof are derived here.
