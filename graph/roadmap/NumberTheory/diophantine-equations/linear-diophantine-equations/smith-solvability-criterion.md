# Smith's criterion for the integer solvability of a linear system

Let $m, n \ge 1$ be integers, let $A$ be an $m \times n$ matrix with integer entries and let $b \in \mathbb{Z}^m$. Let $(A \mid b)$ be the $m \times (n + 1)$ matrix that has $b$ as an additional last column. The rank of an integer matrix is its rank over $\mathbb{Q}$. For an integer matrix $M$ and an integer $r \ge 1$, an $r \times r$ minor of $M$ is the determinant of an $r \times r$ submatrix of $M$; for $r = 0$ the only minor is $1$.

Let $r$ be the rank of $A$. There is an $x \in \mathbb{Z}^n$ with $Ax = b$ if and only if the following two conditions hold:

1. the rank of $(A \mid b)$ is $r$;
2. the greatest common divisor of the $r \times r$ minors of $A$ is equal to the greatest common divisor of the $r \times r$ minors of $(A \mid b)$.

## Expansion

Let $P$ and $Q$ be integer matrices with determinant $\pm 1$ such that $D = PAQ$ has the positive entries $d_1, \dots, d_r$ in the first $r$ places of the diagonal and zeros elsewhere, and let $c = Pb$. The system $Ax = b$ has an integer solution exactly if $Dy = c$ has one, that is, if $d_i$ divides $c_i$ for $i \le r$ and $c_i = 0$ for $i > r$. Multiplication by an integer matrix with determinant $\pm 1$ changes neither the rank nor, by the Cauchy–Binet formula, the greatest common divisor of the $r \times r$ minors. So one can replace $A$ by $D$ and $(A \mid b)$ by $(D \mid c)$. The ranks of these two matrices are equal exactly if $c_i = 0$ for $i > r$. In this case the $r \times r$ minors of $(D \mid c)$ that can be different from zero are $d_1 \cdots d_r$ and, up to sign, the products that one gets from it by replacing one factor $d_i$ by $c_i$. Their greatest common divisor is $d_1 \cdots d_r$ exactly if each $d_i$ divides $c_i$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Smith's article for the condition on the greatest common divisors of the minors, compare the statement with it and give the place.

## Depends on

- [Rank of a matrix](../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Computing the Smith normal form of an integer matrix](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/computing-the-smith-normal-form-of-an-integer-matrix.md)
- [Compound mul](../../../LinearAlgebra/determinants-and-matrix-identities/compound/compound-mul.md), for the minors of a product

## Related topics

- [Integer solvability of a linear system and its congruences](solvability-modulo-every-integer.md)

## Sources

- H. J. S. Smith, "On systems of linear indeterminate equations and congruences", *Philosophical Transactions of the Royal Society of London* 151 (1861), 293–326 (not read; unverified).
