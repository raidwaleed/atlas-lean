# Croot–Lev–Pach lemma for polynomials over a finite field

Let $F$ be a finite field with $q$ elements, let $n \ge 1$ and $d \ge 0$ be integers, and let $P \in F[X_1, \dots, X_n]$ be a polynomial of [total degree](../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/total-degree-by-exponent-sums.md) at most $d$. Let $A$ be a subset of $F^n$ with $P(a + b) = 0$ for all $a, b \in A$ with $a \ne b$. Let $N$ be the number of the vectors $(e_1, \dots, e_n)$ of integers with $0 \le e_i \le q - 1$ for all $i$ and $e_1 + \dots + e_n \le d/2$. Then

$$\bigl| \{ a \in A : P(a + a) \ne 0 \} \bigr| \le 2N .$$

## Expansion

The matrix $(P(a + b))_{a, b \in A}$ is diagonal, so its rank is the number on the left. One expands $P(x + y)$ as a sum of terms $c\, x^\alpha y^\beta$ with $|\alpha| + |\beta| \le d$, where $|\alpha|$ is the sum of the exponents. In each term $|\alpha| \le d/2$ or $|\beta| \le d/2$. Since $z^q = z$ for all $z \in F$, every function $x \mapsto x^\alpha$ on $F^n$ is equal to one with exponents at most $q - 1$ and a sum of exponents that is not larger. So the matrix is the sum of at most $N$ matrices of the form $(x^\alpha\, u(y))$ and at most $N$ matrices of the form $(v(x)\, y^\beta)$, with functions $u$ and $v$ on $A$. All columns of the sum lie in the span of the at most $2N$ first factors, so its rank is at most $2N$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Croot, Lev and Pach for the lemma on polynomials that vanish at the sums of different elements of a set, compare the statement with it, in particular the field and the condition on the degree in each variable, and give the place.

## Depends on

- [Field](../../Algebra/rings-and-fields/field.md), for $F$
- [Total degree of a multivariate polynomial](../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/total-degree-by-exponent-sums.md), for the condition on $P$
- [Evaluation of a multivariate polynomial in its coefficient semiring](../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariate-evaluation.md), for the values of $P$

## Proof depends on

- [Rank of a matrix](../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md), for the rank
- [Every element of a field with $q$ elements satisfies $a^q = a$](../../FieldTheory/finite-fields/structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md), for the reduction of the exponents
- [Column–row factorization](../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/exists-eq-mul-of-rank.md), for rank as the dimension of the column span over a field

## Related topics

- [Ellenberg–Gijswijt bound for progression-free sets over the field of three elements](ellenberg-gijswijt-bound.md)

## Sources

- E. Croot, V. F. Lev and P. P. Pach, *Progression-free sets in $\mathbb{Z}_4^n$ are exponentially small*, Annals of Mathematics 185 (2017), 331–337 (not read; unverified).
