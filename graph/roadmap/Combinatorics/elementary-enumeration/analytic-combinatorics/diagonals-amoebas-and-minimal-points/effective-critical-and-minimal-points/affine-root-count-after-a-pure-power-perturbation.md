# Affine root count after a pure-power perturbation

Let $K$ be a field, let $n\ge 1$, and fix positive integers $d_1,\ldots,d_n$.
Suppose $f_i\in K[x_1,\ldots,x_n]$ has total degree at most $d_i$ for each $i$.
Set $D=\prod_{i=1}^n d_i$.

For all but finitely many $t\in K$, the system

$$
f_i(x)+t x_i^{d_i}=0\qquad(1\le i\le n)
$$

has at most $D$ distinct solutions in $K^n$. No finiteness condition is imposed on the
common zero set at $t=0$. Over an infinite field the exceptional set cannot exhaust the
parameter space.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Total degree of a multivariate polynomial](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/total-degree-by-exponent-sums.md)

## Proof depends on

- [Number of default-padded finite tuples](../../../functions-with-prescribed-values/card-pi-finset-on.md), with every index active, for the $D$ exponents in the box $0\le b_i<d_i$.
- [Nonzero commutative rings have the strong rank condition](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/comm-ring-strong-rank-condition.md), to find nonzero weights on $D+1$ points annihilating evaluation of all box monomials.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the leading coefficient of the determinant of the perturbed coefficient matrix.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), for the exceptional parameters.
- [Zero determinant and nonzero solutions of a homogeneous system](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md), applied to the weighted evaluations of all monomials of total degree at most $D$.
- [Evaluation at an affine point](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/eval-at.md), with $n-1$ in place of $n$, so evaluation respects sums and products of polynomials.
- On $D+1$ distinct points, a product of $D$ affine linear factors can separate any chosen point from the others.

## Expansion

Isolate the interpolation step for a finite set of points in affine space and the determinant test on the monomials of bounded total degree.

## Sources

The perturbation bound is derived here.
