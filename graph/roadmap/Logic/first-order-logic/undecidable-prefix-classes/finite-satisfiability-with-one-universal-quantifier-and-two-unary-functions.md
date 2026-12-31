# Finite satisfiability of sentences with one universal quantifier and two unary functions is undecidable

No algorithm decides whether a sentence $\forall x\, \varphi$ has a finite model, where $\varphi$ is a quantifier-free formula built with equality from the variable $x$ and two unary function symbols, with no relation symbols and no constants. In the notation of [prefix-vocabulary classes](prefix-vocabulary-classes.md), finite satisfiability is undecidable for $[\forall, (0), (2)]_=$.

## Expansion

- Check Theorem 4.0.1, Definition 2.1.35 and Theorem 2.1.30 in the book below, in particular that the two-unary-function translation excludes constants as well as relation symbols and preserves finite satisfiability.

## Depends on

- [Prefix-vocabulary classes](prefix-vocabulary-classes.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Trakhtenbrot's theorem on finite satisfiability](../../model-theory/undecidable-theories/theories-of-finite-structures/trakhtenbrot-s-theorem-on-finite-satisfiability.md), already for equality and a single binary relation
- [Sentences with one universal quantifier and two unary functions or one binary function are undecidable](one-universal-quantifier-with-function-symbols.md), specifically the effective translation into the constant-free two-unary-function class preserving finite satisfiability in both directions
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Related results

- [Satisfiability of relational calculus queries is undecidable](../../../ComputerScience/databases/query-language-expressiveness/satisfiability-of-relational-calculus-queries-is-undecidable.md), for queries over finite database instances

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), Theorem 4.0.1 (the class is a conservative reduction class), Definition 2.1.35 (conservative reductions, which preserve finite satisfiability) and Theorem 2.1.30 (Trakhtenbrot's theorem) (not read; unverified).
- Y. Gurevich, "The decision problem for standard classes", *The Journal of Symbolic Logic* 41(2):460–464, 1976, doi:[10.2307/2272244](https://doi.org/10.2307/2272244), Main Theorem in Section 2, with the proof for two unary functions in Section 3 (not read; unverified).
