# Positive arithmetic gates with squarefree negative terms

Let $k\ge 0$ be an integer and let $F\in\mathbb Z[X_1,\ldots,X_k]$ be given by a finite list of coefficients and exponent vectors. Write $\mathbb N=\{0,1,\ldots\}$ and $\mathbb N_{>0}=\{1,2,\ldots\}$. There is an algorithm that constructs $s\ge 1$ and an integer polynomial $E$ in $s$ variables with the following properties:

1. $E(y)\ge 0$ for all $y\in\mathbb N_{>0}^s$.
2. The two equations have equivalent solvability:

    $$\bigl(\exists x\in\mathbb N^k,\ F(x)=0\bigr)\quad\Longleftrightarrow\quad\bigl(\exists y\in\mathbb N_{>0}^s,\ E(y)=0\bigr).$$

3. After collecting terms, every monomial with negative coefficient in $E$ is nonconstant and squarefree: each variable occurs in it with exponent zero or one.

The polynomial $E$ can be taken to be a sum of squares of residuals of the forms

$$u-1,\qquad u-v,\qquad u-v-w,\qquad u-vw,$$

where $u,v,w$ denote distinct variables within each residual. The input polynomial may have repeated factors, be constant or be zero.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md): the coefficients and exponent vectors of a finite formal sum.
- [Inputs of Hilbert's tenth problem](../../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/h10-input.md): encoding a polynomial by its number of unknowns and list of terms.

## Proof depends on

- [A polynomial as a linear form in products of its unknowns](../../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/a-polynomial-as-a-linear-form-in-products-of-unknowns.md): evaluating monomials by multiplication gates on previously computed variables.

## Expansion

Separate the conversion to positive inputs from the use of distinct operand variables in the squared residuals.

## Sources

- The positive-variable construction and the restriction on negative terms are derived here.
