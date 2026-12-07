# The Albertson–Berman conjecture, as a statement

The Albertson–Berman conjecture
(M. O. Albertson and D. M. Berman, 1979): every planar simple graph on `n` vertices has an induced
forest with at least `n / 2` vertices, planarity meaning a straight-line drawing in the plane with
distinct points for distinct vertices and no two edges meeting except at common endpoints (for
finite graphs equivalent to planarity by Fáry's theorem).

As of 7 December 2026, the Lean statement `conjecture_refuted`, the negation of this statement, is
proved in this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom
check: only `propext`, `Classical.choice`, `Quot.sound`, as verified at commit
d24183892a69db8c643952f7d335601c241eb883). Its proof uses the counterexample reported in the
unrefereed preprint *A 15/31 Counterexample Family to the Albertson-Berman Conjecture*,
arXiv:2608.17350v1 (submitted 18 August 2026), by Heejae Jung.

## Remarks

**The source's claims beyond the statement above.** The Open Problem Garden credits the conjecture to M. O. Albertson and D. M. Berman, "A conjecture on planar graphs", in *Graph Theory and Related Topics* (J. A. Bondy and U. S. R. Murty, eds.), Academic Press, 1979, p. 357 (bibliography entry [AB]), and writes that there are counterexamples by Heejae Jung (doi:10.5281/zenodo.21883880) and by Mikhail Makarov (arXiv:2608.13964, posted on 14 August 2026). In the unrefereed preprint arXiv:2608.17350v1 (submitted 18 August 2026), Heejae Jung writes in the abstract that an explicit plane triangulation $T$ with 31 vertices and $a(T) = 15$ refutes the conjecture, where $a(T)$ is the number of vertices of a largest induced forest of $T$. The source of the counterexample is an unrefereed preprint, and the Open Problem Garden is an open wiki.

## Sources

- Open Problem Garden, Large induced forest in a planar graph (node 46634), https://www.openproblemgarden.org/op/large_induced_forest_in_a_planar_graph.
