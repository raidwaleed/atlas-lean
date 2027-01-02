# Affine schedule construction and chamberwise iteration counts

This node covers two questions about bounded affine loop nests that are distinct from the choice of tiling rows: Feautrier's construction of multidimensional affine schedules, including how many affine coordinates are needed to order all dependent instances, and Clauss and Loechner's chamberwise quasipolynomial counts of the instances of a parametric iteration domain. Both results are stated below in outline; the Expansion lists what a settled page must contain.

Every static-control affine loop nest with bounded iteration domains admits a valid multidimensional affine schedule computed via iterative Farkas linear programs, and the number of integer iterations in any parametric rational polytope is given by a piecewise Ehrhart quasipolynomial across convex parameter chambers.

In the [polyhedral loop model](affine-loop-nests-and-iteration-domains.md):

**1. Multidimensional scheduling (Feautrier, 1992).** Any static-control affine loop nest with bounded iteration domains admits a finite-dimensional lexicographic affine schedule $\Theta_S = (\theta_S^{(1)}, \dots, \theta_S^{(k)})$ into $\mathbb{Z}^k$ satisfying

$$
\Theta_S(\vec{i}, \vec{p}) \prec_{\mathrm{lex}} \Theta_T(\vec{j}, \vec{p})
$$

on every dependence polyhedron, constructed greedily by repeatedly maximizing the set of strongly satisfied dependences via [Farkas linear constraints](affine-schedules-and-farkas-legality-characterization.md).

**2. Parametric Ehrhart counting (Clauss and Loechner, 1998).** For a parametric rational polytope $\mathcal{D}(p) = \{i \in \mathbb{Z}^d : A i + B p + c \ge 0\}$, the parameter space partitions into finitely many convex *chambers* on each of which $|\mathcal{D}(p)|$ is an Ehrhart quasipolynomial in $p$ of degree at most $d$, enabling exact compile-time footprint and memory-traffic counting.

## Expansion

- Specify the dependence hypotheses for a schedule assigning each instance $(S,x)$ an integer tuple $\Theta_S(x,p)$ affine in the iterators $x$ and parameters $p$, with $\Theta_S(x,p)$ strictly before $\Theta_T(y,p)$ in lexicographic order on every dependence from $(S,x)$ to $(T,y)$.
- State the incremental construction with Farkas constraints, identifying which dependences must stay weakly ordered, which can be made strict together and what bounds the number of rows before termination.
- Specify how to select independent rows under the PLuTo objective, when to drop satisfied dependences and in what sense the resulting permutable bands are maximal.
- State Ehrhart's theorem for integer dilates of a rational polytope, including the degree and period of its counting quasipolynomial.
- For a bounded iteration domain $D(p)=\{x\in\mathbb Z^d:Ax+Bp+c\ge 0\}$ with integer parameters and fixed rational data, specify the convex parameter chambers, their boundaries and the hypotheses for a quasipolynomial count of degree at most $d$ on each chamber.
- Distinguish the iteration counts needed to count distinct memory locations from those counting accesses with multiplicity.

## Depends on

- [Affine loop nests and polyhedral iteration domains](affine-loop-nests-and-iteration-domains.md)
- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)
- [Dependence distances in a statement-wise affine transformation](affine-scattering-distances.md)
- [PLuTo's affine bound on dependence distances](pluto-affine-distance-bound.md)
- [Legal affine schedules and Feautrier's Farkas characterization](affine-schedules-and-farkas-legality-characterization.md)
- [Loop tiling legality for fully permutable loop bands](loop-tiling-legality-for-fully-permutable-bands.md)

## Proof depends on

None.

## Sources

- Band selection: U. Bondhugula, A. Hartono, J. Ramanujam and P. Sadayappan, [*A Practical Automatic Polyhedral Parallelizer and Locality Optimizer*](https://www.ece.lsu.edu/jxr/Publications-pdf/pldi08.pdf), PLDI 2008, author copy, §3.2, (5)–(6) and the discussion of independent solutions (PDF pp. 3–4). [ACM proceedings edition](https://doi.org/10.1145/1375581.1375595), pp. 101–113, §3 (not read; unverified).
- Schedule construction: P. Feautrier, [*Some Efficient Solutions to the Affine Scheduling Problem. Part II. Multidimensional Time*](https://doi.org/10.1007/BF01379404), International Journal of Parallel Programming 21(6), 1992, pp. 389–420, §§2–4 (not read; unverified).
- Parametric counting: P. Clauss and V. Loechner, [*Parametric Analysis of Polyhedral Iteration Spaces*](https://doi.org/10.1023/A:1008069920230), Journal of VLSI Signal Processing Systems 19(2), 1998, pp. 179–194, §3 (not read; unverified).
