# Jacobi's identity for complementary minors of the inverse matrix

Let $R$ be a commutative ring with identity, let $n \ge 1$, and let $A$ be an $n \times n$ matrix over $R$ whose determinant is a unit of $R$. For subsets $I$ and $J$ of $\{1, \dots, n\}$ and an $n \times n$ matrix $M$ let $M_{I, J}$ be the submatrix of $M$ with the rows in $I$ and the columns in $J$, both in increasing order, and let $I^c = \{1, \dots, n\} \setminus I$. The determinant of the empty matrix is $1$. If $I$ and $J$ have the same number of elements, then

$$
\det \bigl( (A^{-1})_{I, J} \bigr) = (-1)^{\sum_{i \in I} i + \sum_{j \in J} j}\, \frac{\det (A_{J^c, I^c})}{\det A}.
$$

## Expansion

Let $k$ be the number of elements of $I$ and of $J$, and let $B = A^{-1}$. Move the rows in $J$ of $A$ to the top and the columns in $I$ of $A$ to the left, without changing the order inside $J$, $J^c$, $I$ and $I^c$. This gives a matrix $A'$ with $\det A' = (-1)^{\sum_{i \in I} i + \sum_{j \in J} j} \det A$. Its inverse $B'$ is obtained from $B$ by moving the rows in $I$ to the top and the columns in $J$ to the left. Let $M$ be the matrix whose first $k$ rows are those of $B'$ and whose last $n - k$ rows are those of the identity matrix. Then $M$ is block upper triangular with the diagonal blocks $B_{I, J}$ and the identity matrix, so $\det M = \det B_{I, J}$. The first $k$ rows of $M A'$ are those of the identity matrix, and its last $n - k$ rows are those of $A'$. So $M A'$ is block lower triangular with the diagonal blocks the identity matrix and $A_{J^c, I^c}$, and $\det(M A') = \det A_{J^c, I^c}$. Comparison of the determinants gives the identity. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Horn and Johnson for the identity on the minors of the inverse matrix, compare the statement and the sign with it and give the place.

## Depends on

- [Inverse of a square matrix](../matrix-algebra/invertible-matrices/inv.md)
- [Leibniz formula for the determinant](determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Determinant of a matrix product](determinants-of-matrices/det-mul.md)
- [Determinant with an invertible top left block](block-determinants-and-schur-complements/schur-complements/determinant-with-an-invertible-top-left-block.md), for the block triangular matrices, after an exchange of the two blocks for $M$

## Related topics

- [Carroll (Desnanot–Jacobi) identity](desnanot-jacobi-identity/carroll-identity.md)
- [Compound](compound/compound.md)

## Sources

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013 (not read; unverified).
