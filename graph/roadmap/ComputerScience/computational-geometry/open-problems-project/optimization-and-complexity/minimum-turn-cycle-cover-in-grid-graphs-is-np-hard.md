# Minimum-turn cycle cover in grid graphs is NP-hard

The decision version of the [minimum-turn cycle cover problem](minimum-turn-cycle-cover-of-a-grid-graph.md), whether a given planar grid graph has a cycle cover of turn cost at most a given budget, is NP-hard, counting each $90^\circ$ turn as one and each $180^\circ$ U-turn as two.

Finding a minimum-turn cycle cover is therefore NP-hard as well, even for planar grid graphs that have a cycle cover: a polynomial-time algorithm for it would also settle the decision version in polynomial time. A grid graph with an isolated vertex has no cycle cover. Every other grid graph has one, and comparing the least turn cost with the budget gives the answer.

## Depends on

- [Minimum-turn cycle cover of a grid graph](minimum-turn-cycle-cover-of-a-grid-graph.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [1-IN-3-SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/1-in-3-sat/one-in-three-sat-np-complete.md)

## Remarks

Fekete and Krupke prove hardness for general grid graphs (Abstract, Theorem 1). The Open Problems Project, problem 53, records the contrasting result of Arkin et al.: on thin grids, which have no induced $2\times 2$ square, one can find an optimal cover or report infeasibility in polynomial time.

## Sources

- S. P. Fekete and D. Krupke, "Covering Tours and Cycle Covers with Turn Costs: Hardness and Approximation", *Algorithms and Complexity* (CIAC 2019), Lecture Notes in Computer Science 11485, 224–236, doi:[10.1007/978-3-030-17402-6_19](https://doi.org/10.1007/978-3-030-17402-6_19); author copy arXiv:1808.04417v2; journal version "What Goes Around Comes Around: Covering Tours and Cycle Covers with Turn Costs", *Theory of Computing Systems* 68 (2024), 1207–1238, doi:[10.1007/s00224-024-10178-8](https://doi.org/10.1007/s00224-024-10178-8), Theorem 1, proved by a reduction from one-in-three satisfiability in Section 2.1.
- [The Open Problems Project, problem 53](https://topp.openproblem.net/p53), source file `Problems/P.000053` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Status/Conjectures and Partial and Related Results.
