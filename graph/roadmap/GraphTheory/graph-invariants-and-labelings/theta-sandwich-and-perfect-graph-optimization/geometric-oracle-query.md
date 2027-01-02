# Strong and weak geometric oracle queries

A geometric oracle query in dimension $n$ specifies one of four problems and its data:

- **Strong separation:** a [well-described polyhedron](well-described-polyhedron.md) $P$ and a point $y\in\mathbb Q^n$.
- **Strong optimization:** such a polyhedron $P$ and a cost vector $c\in\mathbb Q^n$.
- **Weak membership:** a [centered convex body](centered-convex-body.md) $K$, a point $y\in\mathbb Q^n$ and a rational tolerance $\delta>0$.
- **Weak optimization:** such a body $K$, a cost vector $c\in\mathbb Q^n$ and a rational tolerance $\delta>0$.

The set specifies the problem instance. The data sent to an oracle for that set are rational: the point or cost vector and, in the weak problems, the tolerance.

## Sources

- O. Fercoq, "PageRank optimization applied to spam detection", arXiv:1203.1457v1, Section 3, Definitions 1-2 (citing GLS Definition 6.2.2 and Problem 2.1.4).
- R. O'Donnell, CMU 15-859E Lecture 9 (Fall 2011), Definitions 9.3-9.4 and Theorems 9.7 and 9.9 (strong separation, weak membership, weak optimization).
- D. Dadush, C. Peikert, S. Vempala, "Enumerative Lattice Algorithms in Any Norm via M-Ellipsoid Coverings", arXiv:1011.5666v4, Appendix B.2, Definition B.1 (weak membership).
