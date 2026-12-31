# Ramified prime classes and complementary subsets

Let $K$ be an imaginary quadratic field of odd discriminant $D$. Write $C$ for its ideal class group, $R$ for the set of primes dividing $D$, and $\mathfrak l$ for the unique prime of $K$ over $\ell\in R$. Then

$$T\longmapsto d(T)=\prod_{\ell\in T}[\mathfrak l]$$

maps the subsets of $R$ onto $C[2]=\{x\in C:x^2=1\}$. The two subsets mapping to any one class are complementary in $R$.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Decomposition of rational primes in a quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md): the ramified case.
- [Prime number](../../../primes-primality/prime-number.md)
- [Galois group of a ring class field](../../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field-galois-group.md): use the ideal class group for $\mathcal O=\mathcal O_K$.
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [The ring of integers of a number field is a Dedekind domain](../../../algebraic-number-theory/number-fields-embeddings/ring-of-integers-dedekind.md)
- [Unique factorisation of ideals in a Dedekind domain](../../../../RingTheory/dedekind-domains/ideal-unique-factorization.md)
- [Prime factorization isomorphism for fractional ideals](../../../../RingTheory/dedekind-domains/prime-factorization-of-fractional-ideals/factorization-mul-equiv.md)
- [Action on invertible fractional ideals](../../../../RingTheory/dedekind-domains/ring-automorphisms-acting-on-ideals/units-mul-distrib-mul-action.md)
- [Complex conjugation inverts the Galois group of the Hilbert class field](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/complex-conjugation-on-the-hilbert-class-field.md): the identity for an ideal times its conjugate in step 3.
- [Hilbert's Theorem 90 for the multiplicative group](../../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/multiplicative-hilbert-s-theorem-90.md): the cyclic norm-one form.
- [Theta series of an ideal class](../../../modular-forms-q-series/rankin-method-and-holomorphic-projection/theta-series-of-an-ideal-class.md): the unit count for $D\ne-3,-4$.
- [Squarefree divisors as products of distinct primes](../../../../Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/eisenstein-polynomials-of-bounded-height/squarefree-divisors-as-products-of-distinct-primes.md)

## Expansion

Each $\mathfrak l^2=(\ell)$, and $D$ is squarefree by the odd case of the quadratic discriminant formula. Squaring ideals and comparing prime exponents gives $(\sqrt D)=\prod_{\ell\in R}\mathfrak l$. Thus $d(T)^2=1$ and complementary subsets have the same image.

For a class of square one choose a nonzero fractional ideal $I$ representing it. Conjugation acts by inversion since $I\bar I$ is principal, so $\bar I=\alpha I$. Applying conjugation twice shows $\alpha\bar\alpha$ is a positive rational unit in the integer ring, hence $1$. Write $\alpha=\beta/\bar\beta$ by Hilbert 90. Then $\beta I$ is invariant under conjugation. Split primes have equal exponents in conjugate pairs and their paired products are principal; an inert prime is itself principal. Removing these and even powers of the ramified primes leaves a product indexed by a subset of $R$.

If such a product is $(\gamma)$, then $\bar\gamma/\gamma$ is a unit. When $|R|>1$ the only units are $\pm1$: thus $\gamma$ is rational or a rational multiple of $\sqrt D$. A rational factor changes every ramified exponent by an even integer. Hence the subset is empty or full. For $|R|=1$ these are already the only possibilities. Since $D<0$ is an odd quadratic discriminant, $R$ is nonempty. Applying this kernel calculation to the primes occurring in exactly one of two subsets proves the assertion.

## Sources

- The argument is derived here.
