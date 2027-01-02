# Numerical methods for boundary value problems

Discretizations of steady problems, where boundary conditions are imposed at more than one point. For the Dirichlet problem for the Laplacian on the unit square, the five-point difference operator is consistent of second order, satisfies a discrete maximum principle and is stable in the maximum norm with constant $1/8$, so the computed solution converges with error $O(h^2)$; the same pattern, consistency plus stability gives convergence, is the abstract principle behind most convergence proofs for discretizations of linear problems. The eigenvectors of the one-dimensional second-difference operator are sampled sine functions, which gives stability in the discrete $L^2$ norm and underlies the analysis of time stepping and multigrid. For two-point boundary value problems of ordinary differential equations, shooting turns the problem into root finding for the solution of an initial value problem.

Mathematics Subject Classification (MSC2020): 65N06.

- [Monotone grid stencils for linear and fully nonlinear elliptic equations: core results](monotone-grid-stencils-for-linear-core-results.md)
- [Five-point Laplacian](five-point-laplacian.md)
- [Consistency of the five-point Laplacian](consistency-of-the-five-point-laplacian.md)
- [Discrete maximum principle for the five-point Laplacian](discrete-maximum-principle-for-the-five-point-laplacian.md)
- [Maximum-norm stability of the five-point Laplacian](max-norm-stability-of-the-five-point-laplacian.md)
- [Convergence of the five-point Laplacian](convergence-of-the-five-point-laplacian.md)
- [Discrete stability estimate](norm-discrete-error-le.md)
- [Consistency and stability imply convergence](consistency-and-stability-imply-convergence.md)
- [Error order under uniform inverse stability](discrete-error-is-big-o-of-consistency.md)
- [Eigenvectors of the one-dimensional discrete Dirichlet Laplacian](eigenvectors-of-the-one-dimensional-discrete-dirichlet-laplacian.md)
- [Cell flux balances and convergence of diffusion schemes on dual meshes](finite-volumes-for-elliptic-equations/README.md)
- [Discrete stability tests and stabilisation of Galerkin schemes](stability-of-elliptic-discretisations/README.md)
- [Error estimates for elliptic discretisations](error-estimates/README.md)
- [Regularisation of elliptic continuation from partial Cauchy data](ill-posed-elliptic-problems/README.md)
- [Conductivity recovery and inclusion tests in impedance tomography](inverse-elliptic-problems/README.md)
- [Fast Poisson solvers and preconditioning of discrete Stokes systems](solving-discretised-elliptic-equations/README.md)
- [Galerkin bounds for Laplace eigenvalues and spurious discrete Maxwell modes](elliptic-eigenvalue-problems/README.md)
- [Layer potentials and Galerkin discretisation of boundary integral operators](boundary-element-methods/README.md)
- [Transverse discretisation and sine modes for the Laplacian on strips](method-of-lines-for-elliptic-problems/README.md)
- [Flux maps and layer elimination for elliptic equations on nested domains](boundary-contraction-and-invariant-embedding/README.md)
- [Brownian exit laws and random walk solvers for elliptic equations](probabilistic-elliptic-solvers/README.md)
- [Exterior sources and Trefftz approximation of elliptic fields](fundamental-solution-methods/README.md)
- [Weak Dirichlet conditions and cut cells on unfitted meshes](fictitious-domains-for-elliptic-problems/README.md)
- [Shooting method for two-point boundary value problems](shooting-method-for-two-point-boundary-value-problems.md)

## Exact theory for shooting

- [Phase shooting and interior zeros](phase-shooting-and-interior-zeros/README.md)

## Related topics

- [Numerical differentiation](../../quadrature-interpolation-and-differentiation/numerical-differentiation/README.md): the error of the second difference quotient.
- [Finite element method in one dimension](../finite-element-methods/finite-element-method-in-one-dimension/README.md): the Galerkin approach to the same model problems.
- [Comparison principle for the Dirichlet problem on $(0, 1)$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/bvp-comparison.md): the continuous maximum principle in one dimension.
- [Stationary iterative methods](../../numerical-linear-algebra/stationary-iterative-methods/README.md): solving the resulting linear systems.

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 2, Sections 1–5. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
- E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, Mathematical Institute, University of Oxford, version of 2 March 2022, Section 6, "Boundary value problems". <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Chapter 10, Sections 10.1 "Two-point BVP", 10.2 "Shooting" and 10.3 "Differentiation matrices".

- [Five Point Laplacian apply](five-point-laplacian-apply.md)

- [Five Point Laplacian apply restrict](five-point-laplacian-apply-restrict.md)

- [Horizontal mem](horizontal-mem.md)

- [Is Discrete Dirichlet Solution iff](is-discrete-dirichlet-solution-iff.md)

- [Is Discrete Dirichlet Solution restrict iff](is-discrete-dirichlet-solution-restrict.md)

- [Mem boundary Mesh iff](mem-boundary-mesh-iff.md)

- [Mem closed Mesh iff](mem-closed-mesh-iff.md)

- [Mem interior Mesh iff](mem-interior-mesh-iff.md)

- [Vertical mem](vertical-mem.md)
