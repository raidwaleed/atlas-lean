# Warning's congruence for common zeros on parallel affine subspaces over a finite field

Let $K$ be a finite field of characteristic $p$, let $n \ge 0$ and $r \ge 0$ be integers, let $f_1, \dots, f_r \in K[x_1, \dots, x_n]$, and let $d$ be the sum of the total degrees of $f_1, \dots, f_r$, where the total degree of the zero polynomial is taken to be $0$. Let $Z \subseteq K^n$ be the set of the common zeros of $f_1, \dots, f_r$ in $K^n$.

Let $V$ be a linear subspace of $K^n$ with $\dim V \ge d$, and let $a, b \in K^n$. Then

$$|Z \cap (a + V)| \equiv |Z \cap (b + V)| \pmod p.$$

## Expansion

Let $q = |K|$ and suppose that $b - a \notin V$. Choose affine coordinates $t_0, t_1, \dots, t_e$, with $e = \dim V$, on the affine subspace through $a$ with direction $V + K(b - a)$, so that $a + V$ is given by $t_0 = 0$ and $b + V$ by $t_0 = 1$. There is a polynomial $g(t_0)$ of degree at most $q - 2$ with $g(0) = 1$, $g(1) = -1$ and $g(c) = 0$ for the other $c \in K$, because these values have sum $0$. The sum of $g(t_0) \prod_i (1 - f_i^{q-1})$ over all points is the difference of the two numbers in $K$. It is $0$, because the degree of this polynomial is less than $(e + 1)(q - 1)$, so that in each of its monomials some variable has an exponent less than $q - 1$, possibly $0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Warning's article for the congruence between the numbers of common zeros on parallel affine subspaces, compare the statement with it and give the place.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

None.

## Sources

- E. Warning, "Bemerkung zur vorstehenden Arbeit von Herrn Chevalley", *Abhandlungen aus dem Mathematischen Seminar der Universität Hamburg* 11 (1936), 76–83 (not read; unverified).
