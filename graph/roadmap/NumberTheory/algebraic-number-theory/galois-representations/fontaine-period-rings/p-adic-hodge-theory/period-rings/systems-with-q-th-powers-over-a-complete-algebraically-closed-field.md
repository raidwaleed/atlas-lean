# Systems with q-th powers over a complete algebraically closed field

Let $F$ be an algebraically closed field of characteristic $p > 0$ that is complete for a nontrivial nonarchimedean absolute value, $\mathcal O$ its valuation ring and $\mathfrak m$ the maximal ideal of $\mathcal O$. Let $q$ be a power of $p$ with $q > 1$, and let $n \ge 1$. Let $M$ be an $n \times n$ matrix with entries in $\mathfrak m$ and $\det M \ne 0$, let $N_1, \dots, N_n$ be polynomials in $X_1^p, \dots, X_n^p$ with coefficients in $\mathfrak m$, and let $b \in \mathcal O^n$. Then the system

$$
X_i^q = \sum_{j=1}^n M_{ij} X_j + N_i(X_1, \dots, X_n) + b_i \qquad (1 \le i \le n)
$$

has exactly $q^n$ solutions in $\mathcal O^n$.

For example, if $M'$ is any $n \times n$ matrix with entries in $\mathfrak m$, the system $X^{(q)} = M X + M' X^{(q^2)} + b$ has exactly $q^n$ solutions in $\mathcal O^n$, where $X^{(r)}$ is the vector of the $r$-th powers of the entries of $X$.

## Depends on

- [Algebraically closed field](../../../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Valuation domain: divisibility is total](../../../../../../RingTheory/valuation-rings/valuation-domain-divisibility.md)
- [Leibniz formula for the determinant](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Free quotients of restricted power series rings](../../../../../../RingTheory/local-rings/adic-and-derived-completion/adic-completion/free-quotients-of-restricted-power-series-rings.md), for the rank $q^n$
- [Structure theorem: an Artinian ring is a finite product of Artinian local rings](../../../../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-product-of-local-rings.md)
- [Nakayama's lemma for finitely generated submodules](../../../../../../RingTheory/local-rings/nakayama-lemma.md)
- [Maximal ideals of a finitely generated algebra over an algebraically closed field](../../../../../../RingTheory/ideals-and-constructions/hilbert-s-nullstellensatz/maximal-ideals-of-finitely-generated-algebra-over-alg-closed.md)
- [Valuation rings are integrally closed](../../../../../../RingTheory/valuation-rings/discrete-valuation-rings/valuation-ring-integrally-closed.md)
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md), for the integrality of the values of a point
- [A finite-dimensional algebra over a field is Artinian](../../../../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/finite-dimensional-algebra-artinian.md)

## Expansion

The algebra behind the count has a page, listed first under Proof depends on: convergent power series over $\mathcal O$ modulo the equations are a free $\mathcal O$-module with the basis of the monomials with all exponents less than $q$, once a translation has made the constant terms lie in $\mathfrak m$. The solutions in $\mathcal O^n$ are the $F$-valued points of this algebra over $F$, which is a product of copies of $F$, as the Jacobian matrix of the equations is the constant invertible matrix $-M$. These steps are short and need no further pages. It remains to settle the new page.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), Lemma 7.48, p. 185, for the example over the fraction field of Fontaine's ring $R$ (not read; unverified).
- The form given here and its proof are derived here.
