# Nonlinear equations and optimisation methods

Bisection, fixed-point iteration and Newton’s method for nonlinear equations; line search, Barzilai–Borwein steps, nonlinear conjugate gradients, quasi-Newton and trust-region methods, and adjoint gradients for optimisation.

Mathematics Subject Classification (MSC2020): 65K10.

- [Trust regions, direct search and discretisation of energy minimisation: core results](trust-regions-direct-search-core-results.md)
- [Rational brackets for square roots of natural numbers](rational-brackets-for-square-roots-of-natural-nu/README.md)
- [Barzilai–Borwein step size](barzilai-borwein-step-size/README.md)
- [Bisection method](bisection-method/README.md)
- [Fixed-point iteration](fixed-point-iteration/README.md)
- [Line search methods](line-search-methods/README.md)
- [Newton's method](newton-s-method/README.md)
- [Nonlinear conjugate gradient methods](nonlinear-conjugate-gradient-methods/README.md)
- [Quasi-Newton methods](quasi-newton-methods/README.md)
- [Trust-region methods](trust-region-methods/README.md)
- [Simultaneous iteration and conditioning for zeros of polynomials](polynomial-root-finding/README.md)
- [Bracketing and convergence orders of scalar root finders](root-finding-in-one-variable/README.md)
- [Newton and Broyden iterations for zeros of nonlinear vector maps](systems-of-nonlinear-equations/README.md)
- [Linearisation and contour techniques for spectra of matrix functions](nonlinear-matrix-eigenvalues/README.md)
- [Path following and damped Newton iteration for finding roots and fixed points](homotopy-and-global-methods/README.md)
- [Projection, penalty and active-set methods for obstacle problems](numerical-variational-inequalities/README.md)
- [Adjoint formula for an implicitly defined output](adjoint-gradient-eq.md)

## Remarks

Beyond the adjoint formula linked above, the notes make the following claims.

For a scalar output with $P$ parameters, Johnson contrasts the $P$ linear solves for the state sensitivities with one solve of the transposed system for the adjoint and relates the adjoint calculation to reverse-mode differentiation (backpropagation) (§1 of the notes below) (not read; unverified).

## Sources

- S. G. Johnson, *Notes on adjoint methods for 18.335*, MIT, created 2006, updated April 30, 2021: §2 (Linear equations), the adjoint equation (1) and the gradient formula for $Ax = b$; §3 (Nonlinear equations), the adjoint equation (2) and the gradient formula (3); §1 on the cost comparison and the relation to backpropagation and reverse-mode differentiation. (not read; unverified)
