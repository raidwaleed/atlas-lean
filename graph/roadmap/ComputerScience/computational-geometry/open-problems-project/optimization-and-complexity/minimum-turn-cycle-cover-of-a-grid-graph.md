# Minimum-turn cycle cover of a grid graph

A *planar grid graph* $G$ has as vertices a finite set of points of the integer lattice $\mathbb{Z}^2$, and an edge between every two of them at distance $1$. A *cycle* in $G$ is a closed walk: a cyclic sequence of at least two vertices in which consecutive vertices are adjacent. It *covers* every vertex it passes through, and it may pass through a vertex more than once. A *cycle cover* of $G$ is a set of cycles that together cover every vertex of $G$; a vertex may be covered by several cycles, or several times by one.

Each time a cycle passes through a vertex it either goes straight on, at no cost, turns by $90^\circ$, at a cost of one turn, or reverses by $180^\circ$ back along the edge it arrived on (a *U-turn*), at a cost of two turns. The *turn cost* of a cycle cover is the total cost over all its cycles and all their passages through vertices. The **minimum-turn cycle cover problem** asks for a cycle cover of $G$ of least turn cost. Its *decision version* asks, given $G$ and an integer $k \ge 0$, whether $G$ has a cycle cover of turn cost at most $k$.

A vertex without neighbours lies on no cycle, so a grid graph with an isolated vertex has no cycle cover. A cycle that runs along one edge and back has two U-turns and costs four turns.

## Depends on

None: the problem is stated from lattice points and walks.

## Sources

- E. M. Arkin, M. A. Bender, E. D. Demaine, S. P. Fekete, J. S. B. Mitchell and S. Sethia, "Optimal covering tours with turn costs", *SIAM Journal on Computing* 35 (2005), 531–566, doi:[10.1137/S0097539703434267](https://doi.org/10.1137/S0097539703434267); author copy arXiv:cs/0309014v2, Sections 1 and 2: coverage counts visits and the cost adds up the turns at all visits.
- S. P. Fekete and D. Krupke, "Covering Tours and Cycle Covers with Turn Costs: Hardness and Approximation", *Algorithms and Complexity* (CIAC 2019), Lecture Notes in Computer Science 11485, 224–236, doi:[10.1007/978-3-030-17402-6_19](https://doi.org/10.1007/978-3-030-17402-6_19); author copy arXiv:1808.04417v2; journal version "What Goes Around Comes Around: Covering Tours and Cycle Covers with Turn Costs", *Theory of Computing Systems* 68 (2024), 1207–1238, doi:[10.1007/s00224-024-10178-8](https://doi.org/10.1007/s00224-024-10178-8), Sections 1.2 and 2.1: cycles must collectively visit every required vertex, and reversing direction costs two quarter-turns.
- [The Open Problems Project, problem 53](https://topp.openproblem.net/p53), source file `Problems/P.000053` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement.
