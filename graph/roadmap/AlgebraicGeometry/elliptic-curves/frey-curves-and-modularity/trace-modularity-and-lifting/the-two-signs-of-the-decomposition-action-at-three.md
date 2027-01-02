# The two signs of the decomposition action at three

Let $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb F_3)$ be continuous and onto, with mod-three cyclotomic determinant. Put $R=\mathbb Z[\sqrt{-2}]$ and take a homomorphism $\Psi:\mathrm{GL}_2(\mathbb F_3)\to\mathrm{GL}_2(R)$ reducing to the identity under $\sqrt{-2}\mapsto-1$ modulo three. Let $V$ be the complex plane with action $\iota\Psi\rho$ for an embedding $\iota:\mathbb Z[\sqrt{-2}]\hookrightarrow\mathbb C$. Compute local Artin exponents in finite local Galois quotients realizing this action with inertia image that of $I_A$.

Fix a valuation subring $A$ over three with $|\rho(I_A)|=2$. Write $D_A$ for its stabilizer. There is a basis of $V$ in which $I_A$ acts through $\{1,\operatorname{diag}(1,-1)\}$ and every element of $D_A$ acts by a diagonal matrix of signs. The local exponent at this place is one. For an arithmetic Frobenius lift $F\in D_A$ the local denominator on $V^{I_A}$ is $1-\eta X$, where $\eta=1$ if $\rho(F)\in\rho(I_A)$ and $\eta=-1$ otherwise.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Section of reduction modulo three](explicit-section-of-reduction-modulo-three.md), for the ring and reduction convention.
- [Cyclotomic action on roots of unity](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/ell-adic-cyclotomic-character-spec.md), reduced modulo three.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)
- [Decomposition group, inertia and Frobenius coset](../../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/artin-l-functions/artin-local-datum.md)
- [Artin local denominator](../../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/artin-l-functions/artin-local-denominator.md), written with the variable $X$.
- [Invariant codimension](../../../../RingTheory/ramification/finite-ramification-conductors/invariant-codimension.md)
- [Local Artin conductor](../../../../RingTheory/ramification/finite-ramification-conductors/artin-conductor.md)
- [Weighted codimension sum](../../../../RingTheory/ramification/finite-ramification-conductors/weighted-codimension-sum.md)
- [Frobenius at a prescribed valuation](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-of-lies-over-prim.md)
- [Decomposition group of a valuation ring](../../../../RingTheory/ramification/finite-ramification-conductors/decomposition-group.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Centralizer of a subset](../../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)

## Proof depends on

- [The characteristic-zero lift of a surjective mod-three representation](characteristic-zero-lift-of-a-surjective-mod-three-representation.md)
- [Inertia realizes the mod-three cyclotomic character at three](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-the-cyclotomic-character/exists-mem-inertia-subgroup-in-apply-eq.md)
- [Center of the general linear group](../../../../GroupTheory/linear-groups/general-linear-groups/centers-and-orders/general-linear-center.md)
- [Invertible diagonal matrices in dimension two](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/split-cartan.md)
- Commuting with a diagonal matrix having distinct entries forces diagonality (ATLAS, `Matrix.commute_diagonal_left_iff_of_injective`).
- [Decreasing filtration from inertia](../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/ramification-groups-form-a-decreasing-filtration.md)
- [Wild inertia is a $p$-group](../../../../RingTheory/ramification/galois-ramification-quotients/exists-is-complement-ramification-group.md)
- [Order of the image of a subgroup](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/multiplicativity-of-index-in-a-subgroup-chain/order-of-a-subgroup-image.md)
- [Lagrange’s theorem](../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [The inertia contribution has weight one](../../../../RingTheory/ramification/finite-ramification-conductors/conductor-summand-zero.md)

## Expansion

Show that the residual inertia involution $h$ has determinant $-1$, so it has both eigenvalues and is not central in the full linear group. Its centralizer over $\mathbb F_3$ consists of $1,h,-1,-h$. Lift this list, checking the image of $-1$ as well. Distinguish the two cosets by their action on the fixed line. Use the order of the inertia image to remove the positive-index conductor terms.

## Sources

- The statement and argument are derived here.
