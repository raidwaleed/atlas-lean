# Recognizing a vertex visibility graph with a given boundary cycle

**Question (TOPP 17).** The input is a simple graph $G$ on $\{0, \dots, n-1\}$ together with a Hamiltonian cycle $C$ of $G$, written $c_0, c_1, \dots, c_{n-1}$; the cycle is part of the input. The problem asks whether there is a [simple polygon](../../polygons-and-triangulations/simple-polygons.md) with vertices $w_0, \dots, w_{n-1}$ in boundary order such that, for all $k \ne l$, the vertices $c_k$ and $c_l$ are adjacent in $G$ exactly when $w_k$ and $w_l$ see each other, that is, whether $c_k\mapsto k$ is an isomorphism from $G$ to the [vertex visibility graph](vertex-visibility-graph-of-a-simple-polygon.md) carrying $C$ to the polygon’s index cycle. Is this decision problem in [P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)?

## Depends on

- [Vertex visibility graph of a simple polygon](vertex-visibility-graph-of-a-simple-polygon.md)
- [Graph with a Hamiltonian cycle](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

The question does not assume an answer.

## Remarks

TOPP 17 gives both the graph and the Hamiltonian cycle that has to be the boundary; it lists the question as open and records that membership in NP was not known either, while it is known for visibility graphs of pseudo-polygons (Statement, Status/Conjectures, and Partial and Related Results). O'Rourke (1987, §7.2) attributes the question for a prescribed boundary cycle to ElGindy and Avis, notes that one may assume the vertices to be numbered along that cycle, and describes the question as unsolved at that time.

## Sources

- [The Open Problems Project, problem 17](https://topp.openproblem.net/p17), source file `Problems/P.000017` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures and Partial and Related Results.
- J. O'Rourke, *Art Gallery Theorems and Algorithms*, Oxford University Press, 1987, <https://www.science.smith.edu/~jorourke/books/ArtGalleryTheorems/>: §7.2, the visibility graph reconstruction problem.
