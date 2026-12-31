# Expected characteristic polynomial of a random real symmetric matrix with independent entries

Let $n \ge 1$ and let $a_{ij}$, for $1 \le i \le j \le n$, be independent real random variables. Suppose that each of them is integrable with mean $0$ and that $E[a_{ij}^2] = 1$ for all $i < j$. No second moment is assumed for the diagonal entries $a_{ii}$. Put $a_{ji} = a_{ij}$ for $i < j$ and let $A = (a_{ij})$ be the resulting real symmetric $n \times n$ matrix, with identity matrix $I$ of the same size. Then, for every real $x$, the random variable $\det(xI - A)$ is integrable and

$$
E\bigl[ \det(xI - A) \bigr] = \mathrm{He}_n(x),
$$

where $\mathrm{He}_n$ is the [probabilists' Hermite polynomial](../../../../Algebra/orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/probabilists-hermite.md) of degree $n$, that is,

$$
\mathrm{He}_n(x) = \sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \, \frac{n!}{2^k \, k! \, (n - 2k)!} \, x^{n - 2k}.
$$

## Expansion

Expand the determinant over the permutations of $\{1, \dots, n\}$ and take expectations with independence. A permutation with a cycle of length at least three gives $0$, because an off-diagonal entry on this cycle occurs exactly once in its product. So only the permutations with $\pi^2 = 1$ remain. A fixed point gives the factor $E[x - a_{ii}] = x$, and a transposition gives $E[a_{ij}^2] = 1$ and the sign $-1$. There are $n! / (2^k k! (n - 2k)!)$ permutations with exactly $k$ transpositions and $n - 2k$ fixed points. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Forrester and Gamburd for the mean of the characteristic polynomial of a real symmetric matrix with independent entries, compare the statement with it and give the place.

## Depends on

- [The probabilists’ Hermite polynomials](../../../../Algebra/orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/probabilists-hermite.md)
- [Characteristic polynomial of a square matrix](../../../eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/matrix-charpoly.md)

## Proof depends on

- [Leibniz formula for the determinant](../../../determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [The integral of a product of independent functions](../../../../Probability/foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md)
- [All coefficients of the probabilists’ Hermite polynomials](../../../../Algebra/orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/coefficient-formula.md)

## Sources

- P. J. Forrester and A. Gamburd, "Counting formulas associated with some random matrix averages", *Journal of Combinatorial Theory, Series A* 113 (2006), 934–951 (not read; unverified).
