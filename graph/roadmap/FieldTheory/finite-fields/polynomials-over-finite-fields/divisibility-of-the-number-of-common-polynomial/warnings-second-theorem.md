# Warning's second theorem on the number of common zeros over a finite field

Let $K$ be a finite field with $q$ elements, let $n \ge 0$ and $r \ge 0$ be integers, let $f_1, \dots, f_r \in K[x_1, \dots, x_n]$, and let $d$ be the sum of the total degrees of $f_1, \dots, f_r$, where the total degree of the zero polynomial is taken to be $0$. Suppose that $d \le n$ and that $f_1, \dots, f_r$ have a common zero in $K^n$. Then they have at least

$$q^{n-d}$$

common zeros in $K^n$.

## Remarks

The Chevalley–Warning theorem, [A degree-sum bound makes the zero count divisible by the characteristic](a-degree-sum-bound-makes-the-zero-count-divisibl.md), concerns the case $d < n$ and gives a divisibility; it does not assume that there is a common zero.

## Expansion

Let $p$ be the characteristic of $K$ and $Z$ the set of the common zeros. If some translate of some linear subspace $V$ of dimension $d$ contains a number of points of $Z$ that is not divisible by $p$, then this holds for each of the $q^{n-d}$ translates of $V$, and each contains a point of $Z$. Otherwise let $L$ be an affine subspace of the largest dimension $k < d$ for which $|Z \cap L|$ is not divisible by $p$; a point of $Z$ is such a subspace of dimension $0$. Each affine subspace of dimension $k + 1$ that contains $L$ then has a point of $Z$ outside $L$, and there are $1 + q + \cdots + q^{n-k-1} \ge q^{n-d}$ of these subspaces, which meet pairwise in $L$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Warning's article for the lower bound $q^{n-d}$ on the number of common zeros, compare the statement with it and give the place.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

- [Warning's congruence for common zeros on parallel affine subspaces over a finite field](zeros-on-parallel-affine-subspaces.md)

## Sources

- E. Warning, "Bemerkung zur vorstehenden Arbeit von Herrn Chevalley", *Abhandlungen aus dem Mathematischen Seminar der Universität Hamburg* 11 (1936), 76–83 (not read; unverified).
- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its Applications 20, Cambridge University Press, 1997 (not read; unverified).
