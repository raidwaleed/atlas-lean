# Intersection nonemptiness of deterministic finite automata is PSPACE-hard

There is a polynomial-time many-one reduction from the [problem of true quantified Boolean formulas](../../../completeness-other-classes/true-quantified-boolean-formulas/tqbf-dec.md) to the problem to decide, for given deterministic finite automata $A_1,\dots,A_m$ over a common finite alphabet, whether $L(A_1)\cap\dots\cap L(A_m)\ne\emptyset$, given as on the page on [membership in PSPACE](intersection-nonemptiness-of-finite-automata-is-in-pspace.md). So the latter problem is hard for [PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md).

The reduction checks that the input decodes to a prefix and a CNF formula, that the variables of the prefix are $0,\dots,n-1$ in some order and that the formula uses no other variable, and maps every other input to a fixed instance without a common word. For $n=0$ it evaluates the closed formula, which is true exactly when it has no clause, and maps it to a fixed instance with or without a common word. For a formula with $n\ge1$ variables and $r$ clauses it gives $n+r$ automata with $O(n)$ states each over an alphabet with $n+3$ letters. A word in the intersection writes down a [verifying sequence](sequences-of-assignments-that-verify-a-quantified-formula.md) of assignments.

## Depends on

- [TQBF as a decision problem](../../../completeness-other-classes/true-quantified-boolean-formulas/tqbf-dec.md)
- [Polynomial-time many-one reduction](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [The complexity class PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Deterministic automata on words](../../../automata-and-formal-languages/regular-languages-and-finite-automata/dfa.md)

## Proof depends on

- [Sequences of assignments that verify a quantified formula](sequences-of-assignments-that-verify-a-quantified-formula.md)
- [TQBF is PSPACE-complete](../../../completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)
- [Transitivity of polynomial-time many-one reductions](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/poly-many-one-red-trans.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- D. Kozen, "Lower bounds for natural proof systems", 18th Annual Symposium on Foundations of Computer Science (FOCS 1977), pp. 254–266, doi:[10.1109/SFCS.1977.16](https://doi.org/10.1109/SFCS.1977.16) (not read; unverified): background, for the hardness.
- The reduction given here and its proof are derived here.
