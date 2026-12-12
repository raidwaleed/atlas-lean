# Complexity of planar freeze-tag

Is it NP-hard to compute a wake-up tree of least makespan for the [freeze-tag problem](the-freeze-tag-problem.md) when the robots lie in the plane $\mathbb{R}^2$ with the Euclidean distance? The same question is asked separately for the plane with the $L_1$ (Manhattan) distance.

The question concerns the exact optimum in a fixed planar metric. Approximation of the makespan in an arbitrary finite metric is [a separate question](approximating-freeze-tag-in-finite-metrics.md).

## Depends on

- [The freeze-tag problem](the-freeze-tag-problem.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. Problem 35 of The Open Problems Project (TOPP) asks both questions above, for the Euclidean and for the $L_1$ plane, in terms of an optimal awakening schedule (Statement). It reports that the problem's originators conjecture NP-hardness in both planes, and that they prove NP-completeness of the decision version in star metrics (Status/Conjectures). Arkin, Bender, Fekete, Mitchell and Skutella state this conjecture for the plane with the Euclidean and with the Manhattan distance (Conjecture 28, Section 4.3), and give a polynomial-time approximation scheme (PTAS) for $L_p$ distances in fixed dimension (Table 1). In a refereed account, Bonichon, Casteigts, Gavoille and Hanusse (DISC 2024, Section 1) report that in two dimensions the problem is still NP-hard with the Euclidean norm, citing [1], and that the question was then open for the other norms; for $L_1$ they record the belief that it is NP-hard too, pointing to [3, Conjecture 28]. Their reference [1] for the Euclidean plane is a workshop abstract (Z. Abel, H. A. Akitaya and J. Yu, "Freeze tag awakening in 2D is NP-hard", 27th Fall Workshop on Computational Geometry, 2017), not a refereed paper. Pedrosa and Silva claim strong NP-hardness in the plane for the $L_p$ distance with each fixed rational $p$, $1 \le p < \infty$, and also for $L_\infty$ (Abstract). The source is an unrefereed preprint.

## Sources

- [The Open Problems Project, problem 35](https://topp.openproblem.net/p35), source file `Problems/P.000035` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement and Status/Conjectures.
- E. M. Arkin, M. A. Bender, S. P. Fekete, J. S. B. Mitchell and M. Skutella, "The freeze-tag problem: how to wake up a swarm of robots", *Algorithmica* 46 (2006), 193–221, doi:[10.1007/s00453-006-1206-1](https://doi.org/10.1007/s00453-006-1206-1); author copy arXiv:cs/0402045v2: Table 1 and Conjecture 28.
- N. Bonichon, A. Casteigts, C. Gavoille and N. Hanusse, "Freeze-Tag in $L_1$ Has Wake-Up Time Five with Linear Complexity", *38th International Symposium on Distributed Computing* (DISC 2024), LIPIcs, Article 9, doi:[10.4230/LIPIcs.DISC.2024.9](https://doi.org/10.4230/LIPIcs.DISC.2024.9), Section 1, and its reference [1].
- L. L. C. Pedrosa and L. de Oliveira Silva, "Freeze-Tag is Strongly NP-hard in 2D with $L_p$ Distances", arXiv:2509.14357v4, <https://arxiv.org/abs/2509.14357v4>: Abstract.
