# Permutation polynomials over a finite local ring

Let $R$ be a finite commutative local ring with identity that is not a field, with maximal ideal $\mathfrak{m}$ and residue field $k = R/\mathfrak{m}$. Let $f \in R[X]$, let $\bar f \in k[X]$ be the polynomial obtained by reducing the coefficients of $f$ modulo $\mathfrak{m}$, and let $\bar f'$ be the formal derivative of $\bar f$. The following are equivalent:

1. the map $R \to R$, $a \mapsto f(a)$, is bijective;
2. the map $k \to k$, $a \mapsto \bar f(a)$, is bijective, and $\bar f'(a) \neq 0$ for every $a \in k$.

## Expansion

If the second condition holds and $f(a) = f(b)$, then $a$ and $b$ are congruent modulo $\mathfrak{m}$. By Taylor's formula $0 = f(b) - f(a) = (b - a)\,(f'(a) + c)$ with some $c \in \mathfrak{m}$. The second factor is a unit, so $a = b$. Thus the map $a \mapsto f(a)$ is injective, and it is bijective since $R$ is finite. Conversely, let this map be bijective. Then the map given by $\bar f$ is surjective, so it is bijective since $k$ is finite. The ideal $\mathfrak{m}$ is nilpotent and not zero, so there is an element $s \neq 0$ of $\mathfrak{m}$ with $s \mathfrak{m} = 0$; in particular $s^2 = 0$. For every $a \in R$ one has $f(a + s) = f(a) + f'(a) s$. If $f'(a)$ were in $\mathfrak{m}$, this would be $f(a)$, and the map would not be injective. So $\bar f'$ has no zero in $k$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in McDonald's book for permutation polynomials over finite local rings, compare the statement with it and give the place.

## Depends on

- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Formal differentiation of a polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/formal-differentiation.md)
- [Permutation polynomial over a finite field](../../../FieldTheory/finite-fields/polynomials-over-finite-fields/permutation-polynomials/is-permutation-polynomial.md), for the condition on $\bar f$

## Proof depends on

- [Uniqueness of a lift of a simple root over a local ring](../../valuation-rings/henselian-local-ring-criteria/uniqueness-of-a-simple-root-lift.md), applied to $f - f(a)$
- [The Jacobson radical of an Artinian ring is nilpotent](../artinian-rings-and-modules/artinian-jacobson-radical-nilpotent.md)

## Sources

- B. R. McDonald, *Finite Rings with Identity*, Pure and Applied Mathematics 28, Marcel Dekker, 1974 (not read; unverified).
- H. Lausch and W. Nöbauer, *Algebra of Polynomials*, North-Holland, 1973 (not read; unverified).
