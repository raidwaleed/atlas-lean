# Coefficient annihilation from consecutive zeros modulo an integer

Let $n\ge 2$ be an integer and $R=\mathbb Z/n\mathbb Z$. Write $\bar t$ for the class of an integer $t$ in $R$. Fix an integer $u$, a nonnegative integer $r$ and coefficients $a_0,\ldots,a_r\in R$. Put $f(X)=\sum_{i=0}^r a_iX^i$ in $R[X]$.

If $f(\overline{u+j})=0$ for every integer $j$ with $0\le j\le r$, then

$$
\overline{r!}\,a_i=0\quad\text{in }R\qquad(0\le i\le r).
$$

The classes tested may repeat. The same factorial applies to all coefficients, even when $a_r=0$; for $r=0$ it is $0!=1$. In particular the conclusion holds for a null polynomial, one whose value is zero throughout $R$. No division by $\overline{r!}$ is required.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)

## Proof depends on

- [A factorial-scaled inverse for the Vandermonde matrix at consecutive integers](factorial-vandermonde-identity.md)
- [Rows of successive powers](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/vandermonde-matrices/rows-of-successive-powers.md)

## Expansion

The two steps are to reduce the integer identity modulo $n$ and to identify the product of the reduced Vandermonde matrix and the coefficient column with the values of $f$, even at repeated residues.

## Sources

- The coefficient annihilation theorem and its null polynomial case are derived here from the factorial-scaled Vandermonde identity. The definition of a null polynomial is the one in *Polynomial functions and null polynomials on a residue ring*.
- Related reference: E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.1, Lemma 4, pp. 5–6, and Theorem 5 and its proof, p. 6 (not read; unverified).
