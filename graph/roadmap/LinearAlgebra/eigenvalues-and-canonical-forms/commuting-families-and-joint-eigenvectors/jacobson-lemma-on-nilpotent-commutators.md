# Jacobson's lemma on nilpotent commutators

Let $K$ be a field, let $n \ge 1$, and suppose that the characteristic of $K$ is $0$ or larger than $n$. Let $A$ and $B$ be $n \times n$ matrices over $K$, and let $C = AB - BA$. If $AC = CA$, then $C^n = 0$.

## Expansion

Let $k \ge 1$. Since $A$ commutes with $C^{k-1}$, one has $C^k = C^{k-1}(AB - BA) = A (C^{k-1} B) - (C^{k-1} B) A$, so the trace of $C^k$ is $0$. Let $\lambda_1, \dots, \lambda_s$ be the different nonzero eigenvalues of $C$ in an algebraic closure of $K$, and let $m_1, \dots, m_s$ be their multiplicities as roots of the characteristic polynomial. Then $m_1 \lambda_1^k + \dots + m_s \lambda_s^k = 0$ for $k = 1, \dots, s$. If $s \ge 1$, the determinant of this system of equations for the $m_i$ is $\lambda_1 \cdots \lambda_s$ times a Vandermonde determinant of different elements, so it is not zero, and all $m_i$ are zero in $K$. This is impossible, because $1 \le m_i \le n$ and the characteristic of $K$ is $0$ or larger than $n$. So $0$ is the only eigenvalue of $C$, its characteristic polynomial is $X^n$, and $C^n = 0$ by the Cayley–Hamilton theorem. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Jacobson's article for the lemma on a commutator that commutes with one of its two factors, compare the statement and the assumption on the characteristic with it and give the place.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Trace of a product in either order](../../linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md)
- [Charpoly pow trace](../characteristic-polynomials-traces-and-newton-identities/sum-roots-charpoly-map-pow-eq-trace-pow.md)
- [Every field has an algebraic closure](../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Rows of successive powers](../../determinants-and-matrix-identities/determinants-of-matrices/vandermonde-matrices/rows-of-successive-powers.md), for the Vandermonde matrix
- [Characteristic polynomial of a square matrix](../characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/matrix-charpoly.md)
- [Cayley–Hamilton theorem for endomorphisms of finite free modules](../characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)

## Related topics

- [Fin Two Commutator](../../determinants-and-matrix-identities/commutators-and-small-matrix-identities/commute-of-commute-commutator-fin-two.md)

## Sources

- N. Jacobson, "Rational methods in the theory of Lie algebras", *Annals of Mathematics* 36 (1935), 875–881 (not read; unverified).
