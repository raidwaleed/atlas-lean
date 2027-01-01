# KD45 SATISFIABILITY is NP-complete

The decision problem [KD45 SATISFIABILITY](kd45-satisfiability-dec.md) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a number $n$ and a formula $\varphi$ of propositional modal logic with one box operator, built from the atoms $u_0, \dots, u_{n-1}$ by conjunction, negation and box (given in postfix notation). Question: is $\varphi$ true at some world of some Kripke model whose accessibility relation is serial (every world has a successor), transitive and Euclidean (if $w R v$ and $w R v'$ then $v R v'$)?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The proof has two independent parts: [KD45 SATISFIABILITY (single-agent belief) belongs to NP](kd45-satisfiability-mem-np.md), and [SAT reduces to KD45 SATISFIABILITY (single-agent belief)](sat-dec-poly-many-one-red-kd45-satisfiab.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- J. Y. Halpern and Y. Moses, "A guide to completeness and complexity for modal logics of knowledge and belief", Artificial Intelligence 54 (1992), 319-379, doi:10.1016/0004-3702(92)90049-4 (preliminary version: Proc. IJCAI-85, 480-490, Theorems 14 and 15).
- J. Y. Halpern and L. C. Rêgo, "Characterizing the NP-PSPACE gap in the satisfiability problem for modal logic", Journal of Logic and Computation 17 (2007), 795-806, doi:10.1093/logcom/exm029.
