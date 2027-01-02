# Finitely presented modules over a valuation ring

Let $R$ be a commutative ring with identity in which, for any two elements $a, b$, $a$ divides $b$ or $b$ divides $a$. Every [valuation domain](../../../valuation-rings/valuation-domain-divisibility.md) is such a ring; here zero divisors are allowed. Let $M$ be a [finitely presented](../../nakayama-and-finite-modules/finite-presentation.md) $R$-module. Then there are $r \ge 0$ and $d_1, \dots, d_r \in R$ with $d_i$ dividing $d_{i+1}$ for $1 \le i < r$ and

$$M \cong R/(d_1) \oplus \dots \oplus R/(d_r).$$

In particular, $M$ is a direct sum of finitely many cyclic modules.

## Expansion

Write $M$ as the cokernel of a matrix with $r$ rows over $R$. If the matrix is not zero, one of its finitely many entries divides all the others, because divisibility is total. Exchanges of rows and of columns bring this entry $d_1$ to the upper left corner. Subtracting multiples of the first row and of the first column makes all other entries of the first column and the first row zero, and $d_1$ still divides all entries of the matrix. Induction on the number of rows, applied to the matrix without its first row and its first column, gives a matrix whose only possible nonzero entries are $d_1, d_2, \dots$ on the diagonal, each dividing the next. Rows without a diagonal entry correspond to $d_i = 0$. Invertible row and column operations do not change the cokernel up to isomorphism. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Warfield for the decomposition of finitely presented modules over a valuation ring, compare the statement and the definition of a valuation ring with it and give the place.

## Depends on

- [Finite presentation of a module](../../nakayama-and-finite-modules/finite-presentation.md)
- [Valuation domain: divisibility is total](../../../valuation-rings/valuation-domain-divisibility.md)

## Proof depends on

None.

## Related topics

- [Structure theorem for finitely generated modules over a principal ideal domain, invariant factor form](../../../../Algebra/modules/structure-theorem-invariant-factor-form.md)

## Sources

- R. B. Warfield, Jr., Decomposability of finitely presented modules, *Proceedings of the American Mathematical Society* 25 (1970), 167–172 (not read; unverified).
- I. Kaplansky, Elementary divisors and modules, *Transactions of the American Mathematical Society* 66 (1949), 464–491 (not read; unverified).
