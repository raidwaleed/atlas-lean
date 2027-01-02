# A separable polynomial whose roots form one Galois orbit is irreducible

Let $F$ be a field and let $f\in F[X]$ be a nonconstant separable polynomial: $f$ and its derivative $f'$ are coprime in $F[X]$. Let $E/F$ be any extension in which $f$ splits, and identify the roots in the splitting field of $f$ with the roots in $E$ using an $F$-embedding of the splitting field into $E$. Suppose that, under the resulting action of the Galois group of $f$, for any two roots of $f$ in $E$ some group element takes the first to the second. Then $f$ is irreducible over $F$.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Coprimality of a polynomial with its derivative](../../../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-polynomials-over-a-commutative-semirin/coprimality-of-a-polynomial-with-its-derivative.md)
- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Galois group of a polynomial](galois-group-of-a-polynomial.md)
- [Transitive action](../../../../../GroupTheory/permutation-groups/group-actions/transitive-action.md)

## Proof depends on

- [Two factors of a separable polynomial have no common root](../../../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-polynomials-over-a-commutative-semirin/factors-of-a-separable-polynomial-have-no-common-root.md)
- [The Galois action on the roots of a polynomial keeps the roots at which a base-field polynomial vanishes](galois-action-preserves-roots-of-polynomials-over-the-base.md)

## Expansion

The two steps of the proof have pages, listed above: two factors of a separable polynomial have no common root in an extension, and the action of the Galois group on the roots of $f$ in $E$ keeps the roots of $f$ at which a polynomial over $F$ vanishes. No further steps need pages. It remains to compare the statement with the proposition cited below, which is for the splitting field.

## Related results

- [The roots of an irreducible polynomial form one Galois orbit](transitivity-on-roots.md): the converse implication, which needs no separability.

## Sources

- The main result is derived here.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Proposition 4.5, p. 49, the implication from a transitive action on the roots to irreducibility, for separable polynomials in their splitting field (not read; unverified).
