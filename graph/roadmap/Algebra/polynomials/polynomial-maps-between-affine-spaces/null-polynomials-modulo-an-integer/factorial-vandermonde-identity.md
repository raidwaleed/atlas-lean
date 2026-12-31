# A factorial-scaled inverse for the Vandermonde matrix at consecutive integers

Let $r$ be a nonnegative integer, $u\in\mathbb Z$ and $S=\{0,\ldots,r\}$. Set $x_j=u+j$ for $j\in S$. For each $j$ form the nodal polynomial omitting $x_j$:

$$
P_j(X)=\prod_{k\in S\setminus\{j\}}(X-x_k)\in\mathbb Z[X].
$$

Define two integer matrices with rows and columns indexed by $S$ by

$$
V_{ji}=x_j^i,\qquad B_{ij}=(-1)^{r-j}\binom{r}{j}[X^i]P_j(X),
$$

where $[X^i]$ extracts the coefficient of $X^i$ and $x_j^0=1$ even for $x_j=0$. Then

$$
BV=r!\,I_{r+1},
$$

with $I_{r+1}$ the identity matrix. For $r=0$ the empty product $P_0$ is $1$ and both matrices are $(1)$.

## Depends on

- [The nodal polynomial of an indexed family](nodal-polynomial.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Rows of successive powers](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/vandermonde-matrices/rows-of-successive-powers.md)

## Proof depends on

- [Evaluating a nodal polynomial](nodal-evaluation.md)
- [Coefficients of a product of affine linear polynomials](../../coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../zeros-of-polynomials/card-roots-le-degree.md)

## Expansion

The two steps to isolate are the value of each product at its omitted node and the recovery of each monomial of degree at most $r$ with the common scale $r!$.

## Sources

- The matrix identity is derived here. The conventions for the products and the order of the powers are those of Mathlib's [`Lagrange.nodal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Lagrange.lean#L537-L538) and [`Matrix.vandermonde`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Vandermonde.lean#L85).
