# Completion of a primitive integer vector to a unimodular matrix

Let $n \ge 1$ and let $a = (a_1, \dots, a_n) \in \mathbb{Z}^n$. There is an $n \times n$ matrix with integer entries, with first row $a$ and with determinant $1$ or $-1$, if and only if the greatest common divisor of $a_1, \dots, a_n$ is $1$. Moreover, if this is the case and $n \ge 2$, then there is such a matrix with determinant $1$.

## Expansion

If a matrix has the first row $a$, then the expansion of its determinant along the first row shows that the determinant is divisible by every common divisor of $a_1, \dots, a_n$. Conversely, let the greatest common divisor be $1$, and regard $a$ as an $n \times 1$ matrix. Its Hermite normal form is the column with the entries $1, 0, \dots, 0$, because the operations on rows do not change the greatest common divisor of the entries. So there is an integer matrix $U$ with determinant $1$ or $-1$ that maps the column $a$ to this column. Then $U^{-1}$ is an integer matrix with the first column $a$, and its transpose has the first row $a$ and determinant $1$ or $-1$. If the determinant is $-1$ and $n \ge 2$, change the sign of the last row. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Newman's book for the completion of a row of coprime integers to a unimodular matrix, compare the statement with it and give the place.

## Depends on

- [Leibniz formula for the determinant](../../../determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Hermite normal form of an integer matrix](hermite-normal-form.md)
- [Expansion of a determinant along a row](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/determinant-expansion-along-a-row.md)
- [Inverse of a square matrix](../../../matrix-algebra/invertible-matrices/inv.md), for the integer inverse of $U$

## Related topics

- [A unit determinant tests whether a family is a basis](../../../eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/basis-test-by-a-unit-determinant.md)

## Sources

- M. Newman, *Integral Matrices*, Pure and Applied Mathematics 45, Academic Press, 1972 (not read; unverified).
