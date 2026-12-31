# Even conductor exponents away from three for the octahedral lift

Let $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb F_3)$ be continuous and onto, with mod-three cyclotomic determinant. Put $R=\mathbb Z[\sqrt{-2}]$ and take a homomorphism $\Psi:\mathrm{GL}_2(\mathbb F_3)\to\mathrm{GL}_2(R)$ reducing to the identity under $\sqrt{-2}\mapsto-1$ modulo three. Let $V$ be the complex plane with action $\iota\Psi\rho$ for an embedding $\iota:\mathbb Z[\sqrt{-2}]\hookrightarrow\mathbb C$. Compute local Artin exponents in finite local Galois quotients realizing this action with inertia image that of $I_A$.

At a valuation subring $A$ above $q\ne3$, assume $q\nmid |\rho(I_A)|$. The local exponent is zero if $\rho(I_A)=1$ and two otherwise. In the latter case $V^{I_A}=0$, so the local denominator is the constant polynomial one.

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

## Proof depends on

- [The characteristic-zero lift of a surjective mod-three representation](characteristic-zero-lift-of-a-surjective-mod-three-representation.md)
- [Inertia away from three fixes cube roots of unity](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/apply-eq-self-of-pow-eq-one-of-mem-inert-2.md)
- [Order of a group element](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Decreasing filtration from inertia](../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/ramification-groups-form-a-decreasing-filtration.md)
- [Wild inertia is a $p$-group](../../../../RingTheory/ramification/galois-ramification-quotients/exists-is-complement-ramification-group.md)
- [Order of the image of a subgroup](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/multiplicativity-of-index-in-a-subgroup-chain/order-of-a-subgroup-image.md)
- [Lagrange’s theorem](../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [The inertia contribution has weight one](../../../../RingTheory/ramification/finite-ramification-conductors/conductor-summand-zero.md)

## Expansion

The lifted inertia image is finite of determinant one. A nonidentity element fixing a nonzero vector would be upper unitriangular in an adapted basis. Use characteristic zero to exclude finite order for such a matrix. Show that no positive-index group contributes to the Artin sum, even if the chosen realization of the local action has a kernel.

## Sources

- The statement and argument are derived here.
