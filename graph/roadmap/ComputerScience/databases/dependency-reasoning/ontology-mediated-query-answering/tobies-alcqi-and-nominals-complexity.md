# Tobies: cardinality restrictions and nominals make ALCQI NEXPTIME-complete

With numbers coded in unary, reasoning with cardinality restrictions on concepts is NEXPTIME-complete for ALCQI but EXPTIME-complete for ALCQ, and adding nominals to ALCQI makes reasoning with general axioms, and even pure concept satisfiability, NEXPTIME-complete.

**Theorem (Tobies, 2000).** Numbers in qualified number restrictions and cardinality restrictions are coded in unary. A *cardinality restriction* is an axiom $(\ge n\ C)$ or $(\le n\ C)$ stating that at least, resp. at most, $n$ elements satisfy the concept $C$.

1. Satisfiability of $\mathcal{ALCQI}$ concepts with respect to sets of cardinality restrictions is $\mathsf{NEXPTIME}$-complete.
2. Satisfiability of $\mathcal{ALCQ}$ concepts with respect to sets of cardinality restrictions is $\mathsf{EXPTIME}$-complete.
3. For $\mathcal{ALCQIO}$, the extension of $\mathcal{ALCQI}$ with nominals, concept satisfiability with respect to general concept inclusions is $\mathsf{NEXPTIME}$-complete, and so is pure concept satisfiability (without any axioms).

The coding matters. If the numbers are written in binary, items 1 and 3 remain true, by the bound of Pratt-Hartmann cited below, but the problem in item 2 becomes $\mathsf{NEXPTIME}$-hard, and hence $\mathsf{NEXPTIME}$-complete by the same bound.

## Expansion

The upper bounds in items 1 and 3 translate the logics, by the standard translation of concepts into formulas with two variables, into $C^2$, two-variable first-order logic with counting quantifiers: a cardinality restriction $(\ge n\, C)$ becomes $\exists^{\ge n} x\, C^*(x)$, and a nominal $\{a\}$ becomes a unary predicate $N_a$ with $\exists^{= 1} x\, N_a(x)$. Satisfiability of $C^2$ is in $\mathsf{NEXPTIME}$ for thresholds in unary (the bound that the source uses) and, by Pratt-Hartmann, also for thresholds in binary; the results here concern satisfiability over arbitrary models, and the finite satisfiability problem of $C^2$, also in $\mathsf{NEXPTIME}$, is a separate result not used. Item 2 is proved in the paper by a separate algorithm that exploits the absence of inverse roles and reduces cardinality restrictions to general axioms with nominals; the reduction is polynomial for unary numbers only. The lower bounds encode bounded domino problems on a $2^n \times 2^n$ torus: cardinality restrictions, or nominals combined with inverse roles and number restrictions, force the grid to be exponentially large and uniquely determined.

Key unstated prerequisites needed before this node is ready for formalization:

- Translation of $\mathcal{ALCQI}$ with cardinality restrictions and nominals into $C^2$.
- $\mathsf{NEXPTIME}$-completeness of satisfiability for $C^2$, with thresholds in unary and in binary.
- $\mathsf{NEXPTIME}$-hardness of the exponential bounded domino problem.

## Depends on

- [ALC satisfiability with general TBoxes is EXPTIME-complete](../../../../Logic/modal-logic/description-logics/alc-with-general-tboxes/alc-general-tbox-satisfiability-exptime-complete.md)
- [The complexity class NEXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nexp.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [ALC satisfiability with general TBoxes is EXPTIME-complete](../../../../Logic/modal-logic/description-logics/alc-with-general-tboxes/alc-general-tbox-satisfiability-exptime-complete.md)
- [The complexity class NEXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nexp.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Sources

- S. Tobies, "The complexity of reasoning with cardinality restrictions and nominals in expressive description logics", Journal of Artificial Intelligence Research 12 (2000), pp. 199–217, [doi:10.1613/jair.705](https://doi.org/10.1613/jair.705) (the complexity results for ALCQ and ALCQI with cardinality restrictions and for ALCQIO; the remarks on the coding of numbers follow the theorem on ALCQI and stand in the conclusion).
- I. Pratt-Hartmann, "Complexity of the two-variable fragment with (binary-coded) counting quantifiers", [arXiv:cs/0411031](https://arxiv.org/abs/cs/0411031) (binary thresholds).
