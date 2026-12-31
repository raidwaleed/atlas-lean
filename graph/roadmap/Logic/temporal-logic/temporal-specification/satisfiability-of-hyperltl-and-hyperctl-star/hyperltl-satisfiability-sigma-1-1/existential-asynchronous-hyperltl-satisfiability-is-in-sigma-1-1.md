# Satisfiability of existential asynchronous HyperLTL is in Σ¹₁

Draw atomic propositions and trace variables from fixed countably infinite sets, and encode the sentences of
[asynchronous HyperLTL](../../asynchronous-extensions-of-hyperltl/asynchronous-hyperltl.md) as natural numbers through a coding computable in both
directions: from a number one can compute whether it encodes a sentence and, if so, the sentence, and the code of a sentence is computable from the
sentence. An E-AHLTL sentence, one whose trajectory quantifier is $\mathsf E$, is *satisfiable* when some nonempty set of infinite traces satisfies it.

**Theorem.** The set of codes of satisfiable E-AHLTL sentences is in the
[analytical class $\Sigma^1_1$](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md).

The witness quantified by the $\Sigma^1_1$ definition consists of an enumeration of a countable model, Skolem functions for its existential trace
quantifiers, and, for every assignment of traces to the trace variables, a trajectory and the table of truth values of the subformulas along it.
The trajectory may depend on the whole assignment.

## Depends on

- [Asynchronous HyperLTL](../../asynchronous-extensions-of-hyperltl/asynchronous-hyperltl.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Countable submodels for asynchronous HyperLTL](../../asynchronous-extensions-of-hyperltl/countable-ahltl-submodels.md)
- [Arithmetic consistency of asynchronous temporal truth tables](../../asynchronous-extensions-of-hyperltl/ahltl-temporal-truth-table.md), applied to the
  traces and the trajectory of each assignment
- [The pairing function is computable](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md), for coding the
  enumeration, the Skolem functions, the trajectories and the tables as sets of natural numbers

## Expansion

A good expansion adds a page for Skolem functions of a model of a sentence with a trace quantifier prefix, and checks the encoding against the proof
of Theorem 2 of the source below.

## Sources

- The statement in this form and its proof are derived here. It is the upper bound of Theorem 2 of G. Regaud and M. Zimmermann, "The Complexity of
  Asynchronous HyperLTL", *Electronic Proceedings in Theoretical Computer Science* 454, 2026, pp. 183–199, arXiv:2606.06091v2, Section 3, proof of
  Theorem 2, pp. 189–190 (not read; unverified).
