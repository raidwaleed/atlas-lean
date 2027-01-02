# The auxiliary resultant is one modulo eight

Let $F=X^n+\sum_{i\in S}X^i+1\in\mathbb Z[X]$ be the zero–one lift with odd $n$ and the allowed exponents. For $G=n(nF-XF')$ the integer resultant satisfies

$$R(F,G)\equiv1\pmod8.$$

This congruence uses the particular support of $F$ and the particular choice of $G$; it is not a congruence for every pair of monic polynomials.

## Proof sketch

The statement and its proof use:

- [Resultant as a Sylvester determinant](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md), for $R(F,G)$.

## Informally uses

- [The resultant as a product of evaluations](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md), for the values of a polynomial at the complex roots of $F$.
- [Coefficient maps preserve the resultant](../../../../../Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/critical-values-of-iterated-polynomial-fibers/resultant-specialization.md), for the reduction modulo $8$.
- [Newton's recurrence for the power sums of a polynomial](../../../../../Algebra/polynomials/deep-power-sum-congruences/poly-power-sum-succ.md), for the power sums of the roots that vanish.
- [Power sums of a polynomial](../../../../../Algebra/polynomials/deep-power-sum-congruences/poly-power-sum.md), which are integers for a monic integer polynomial.
- [Newton’s identities for elementary polynomials and power sums](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/newton-identities.md), for the second elementary symmetric function.
- [Symmetric polynomials in the roots are polynomials in the coefficients](../../../../../Algebra/polynomials/symmetric-polynomial-in-esymm.md), for the integrality of the symmetric functions in the expansion of the resultant.

## Related results

- [When only the diagonal contributes modulo eight](off-diagonal-products.md), the lemma behind the source’s computation with the Sylvester matrix.

## Sources

- A. W. Bluher, [*A Swan-like Theorem*](https://arxiv.org/pdf/math/0406538v2), Finite Fields and Their Applications 12 (2006), 128–138; arXiv:math/0406538v2, §3, pp. 3–4, for the construction and congruence; §4, Lemma 4.1, p. 4, and Lemma 4.4, pp. 7–9, for the general matrix argument. For odd $n\ge5$, the source’s proof needs the padded Sylvester determinant with second degree slot $n-4$ and the full hypotheses (H1)–(H5) of Lemma 4.4. The pivot operations preserve those hypotheses and leave a diagonal block to which Lemma 4.1 applies.
