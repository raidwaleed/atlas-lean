# Every ideal of a polynomial ring in finitely many variables over a field has a finite universal Gröbner basis

Let $k$ be a field, let $n \ge 0$ be an integer and let $I$ be an ideal of $k[x_1, \dots, x_n]$. Then there is a finite subset $U$ of $I$ that is a [Gröbner basis](is-groebner-basis.md) of $I$ for every [monomial order](monomial-order.md) on $k[x_1, \dots, x_n]$. Such a set is called a universal Gröbner basis of $I$.

## Expansion

The ideal $I$ has finitely many initial ideals. For each of them choose a monomial order that gives it, and let $U$ be the union of the reduced Gröbner bases of $I$ for the chosen orders. Let $G$ be one of these reduced bases, for the chosen order $\preceq$, and let $\preceq'$ be another order with the same initial ideal. In each $g \in G$ the leading monomial for $\preceq$ is the only monomial that lies in the initial ideal, so it is also the leading monomial for $\preceq'$. Hence $G$ is a Gröbner basis for $\preceq'$ too. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Sturmfels's book for the existence of a finite universal Gröbner basis, compare the statement with it and give the place.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Monomial order](monomial-order.md)
- [Gröbner basis](is-groebner-basis.md)

## Proof depends on

- [An ideal of a polynomial ring in finitely many variables over a field has finitely many initial ideals](finitely-many-initial-ideals.md)
- [Reduced Gröbner basis](reduced-groebner-basis.md)
- [Uniqueness of the reduced Gröbner basis](uniqueness-of-the-reduced-groebner-basis.md), for the existence and finiteness of the reduced Gröbner basis

## Sources

- B. Sturmfels, *Gröbner Bases and Convex Polytopes*, University Lecture Series 8, American Mathematical Society, 1996 (not read; unverified).
