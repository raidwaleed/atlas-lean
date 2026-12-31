# Recognizing an irreducible plane by Frobenius polynomials

Let $k$ be a finite field with the discrete topology, and let $V,V'$ be two-dimensional continuous representations of $\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ over $k$. Suppose $V$ is irreducible, meaning that it has no stable line. At all but finitely many primes suppose both representations are unramified and their arithmetic Frobenius polynomials $\det(1-FT)$ agree in $k[T]$.

Then $V'$ is irreducible and $V\cong V'$ over $k$. There is no assumption of absolute irreducibility or of semisimplicity of $V'$.

## Depends on

- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Continuous Galois representations and their arithmetic Frobenius polynomials](../../../../NumberTheory/algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/image-of-galois-steps/equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md), for the definitions before the semisimplicity hypothesis.
- [Simple module](../../../../Algebra/modules/simple-module.md)
- [Representations as modules over the group algebra](../../../../RepresentationTheory/representations-of-groups/representations-as-modules-over-monoid-algebras/equivalence-with-the-module-category.md)

## Proof depends on

- [Chebotarev density theorem](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/chebotarev-density-theorem.md), also for the density of all primes by taking the trivial extension.
- [From density one to equality on the whole Galois group](../../../../NumberTheory/algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/image-of-galois-steps/equal-frobenius-polynomials-proof/frobenius-polynomials-on-a-density-one-set.md)
- [Characteristic polynomial in the presence of an invariant submodule](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/charpoly-eq-charpoly-restrict-mul-charpo.md)
- [Semisimple modules as sums of simple modules](../../../../Algebra/modules/simple-and-semisimple-modules/decomposition.md)
- [Semisimple representations with the same characteristic polynomials are isomorphic](../../../../NumberTheory/algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/proof-of-realizability-over-a-finite-subfield/semisimple-representations-with-equal-characteristic-polynomials-are-isomorphic.md)

## Expansion

Discarding finitely many primes does not change Dirichlet density. First extend the equality of polynomials to every group element, before imposing semisimplicity. If $V'$ has a stable line, replace it by the sum of the line and the quotient. This preserves the polynomials but contradicts irreducibility of $V$ by Brauer–Nesbitt. Now apply that theorem to the original pair. Do not replace the polynomial hypothesis by equality of traces alone.

## Sources

- The statement and argument are derived here.
