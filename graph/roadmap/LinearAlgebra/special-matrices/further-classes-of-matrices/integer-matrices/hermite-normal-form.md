# Hermite normal form of an integer matrix

Let $m, n \ge 1$ be integers. An $m \times n$ matrix $H = (h_{ij})$ with integer entries is in (row) Hermite normal form if there are an integer $r$ with $0 \le r \le \min(m, n)$ and indices $1 \le j_1 < j_2 < \dots < j_r \le n$ such that

1. the rows $r + 1, \dots, m$ of $H$ are zero;
2. for $1 \le i \le r$ one has $h_{i j_i} > 0$, and $h_{ij} = 0$ for all $j < j_i$;
3. for $1 \le k < i \le r$ one has $0 \le h_{k j_i} < h_{i j_i}$.

For every $m \times n$ matrix $A$ with integer entries there is exactly one matrix $H$ in Hermite normal form for which there is an $m \times m$ integer matrix $U$ with determinant $1$ or $-1$ and $H = UA$.

## Expansion

For the existence one works through the columns from left to right. By exchanges of rows, changes of sign and additions of integer multiples of one row to another, the Euclidean algorithm makes all but one of the entries of a column zero that are not in the rows already finished. If the remaining entry is not zero, one makes it positive, moves its row directly below the finished rows, reduces the entries above it by adding multiples of this row, and counts the row as finished. This ends when there is no column left or when all rows are finished. For the uniqueness let $L \subseteq \mathbb{Z}^n$ be the set of the integer linear combinations of the rows of $A$. It is also the set of those of the rows of $H$, since $U$ has an integer inverse. For $1 \le j \le n + 1$ let $L_j$ be the set of the vectors in $L$ whose first $j - 1$ entries are zero. The indices $j_i$ are exactly the $j \le n$ with $L_j \ne L_{j+1}$, and $h_{i j_i}$ is the smallest positive number that occurs as an entry with index $j_i$ of a vector in $L_{j_i}$. So $r$, the $j_i$ and the $h_{i j_i}$ are determined by $L$. If $h$ and $h'$ are the $i$-th rows of two such matrices for $A$ with $i \le r$, then $h - h'$ lies in $L_{j_i + 1}$. If it is not zero, its first nonzero entry has an index $j_k$ with $k > i$ and is a multiple of $h_{k j_k}$. But it is a difference of two integers that are at least $0$ and smaller than $h_{k j_k}$, a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Cohen's book for the Hermite normal form of an integer matrix, compare the statement with it, in particular whether it uses row or column operations and where the zero rows or columns stand, and give the place.

## Depends on

- [Leibniz formula for the determinant](../../../determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Inverse of a square matrix](../../../matrix-algebra/invertible-matrices/inv.md), for the integer inverse of $U$

## Related topics

- [Computing the Smith normal form of an integer matrix](../../../eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/computing-the-smith-normal-form-of-an-integer-matrix.md)
- [Hermite normal form, existence](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/coset-representatives-for-the-modular-polynomial/exists-eq-mul-of-det.md), for certain matrices of size two

## Sources

- H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics 138, Springer, 1993 (not read; unverified).
- M. Newman, *Integral Matrices*, Pure and Applied Mathematics 45, Academic Press, 1972 (not read; unverified).
