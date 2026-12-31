# The characteristic-zero lift of a surjective mod-three representation

Let $A=\mathbb Z[\sqrt{-2}]$, let $r\colon A\to\mathbb F_3$ be the ring homomorphism with $r(\sqrt{-2})=-1$, and let $\Psi\colon\mathrm{GL}_2(\mathbb F_3)\to\mathrm{GL}_2(A)$ be a group homomorphism whose reduction by $r$ is the identity, for instance the [explicit one](explicit-section-of-reduction-modulo-three.md).

1. $\det\Psi(g)$ is $1$ if $\det g=1$ and $-1$ if $\det g=-1$. The trace of $\Psi(g)$ does not depend on the choice of $\Psi$: it is $\pm2$ for $g=\pm1$, and for the other $g$ it is

    $$
    \operatorname{tr}\Psi(g)=\begin{cases}0,&\operatorname{tr}g=0,\\ \pm1,&\operatorname{tr}g=\pm1,\ \det g=1,\\ \mp\sqrt{-2},&\operatorname{tr}g=\pm1,\ \det g=-1.\end{cases}
    $$

2. Let $\rho\colon\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)\to\mathrm{GL}_2(\mathbb F_3)$ be a continuous surjective homomorphism whose determinant is the mod-three cyclotomic character, let $\iota\colon A\to\mathbb C$ be a ring homomorphism, and let $\tilde\rho=\iota\circ\Psi\circ\rho\colon\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)\to\mathrm{GL}_2(\mathbb C)$. Then $\tilde\rho$ is continuous and irreducible. Its image is isomorphic to $\mathrm{GL}_2(\mathbb F_3)$, a solvable group of order $48$, and the image in $\mathrm{PGL}_2(\mathbb C)$ is isomorphic to the symmetric group $S_4$. The determinant of $\tilde\rho(\sigma)$ is $1$ if $\sigma$ fixes $\sqrt{-3}$ and $-1$ if not. In particular $\tilde\rho$ is odd: complex conjugations have determinant $-1$.

So $\tilde\rho$ is an odd irreducible two-dimensional Artin representation of octahedral type, whose traces are known from the traces and determinants of $\rho$ alone, up to the elements with $\rho(\sigma)=\pm1$.

## Depends on

- [A section of reduction for two-by-two matrices over the field of three elements](explicit-section-of-reduction-modulo-three.md)
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md), here the field of three elements.
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), here the two terms of a two-by-two determinant.
- [Irreducible complex matrix representation](../../../../RepresentationTheory/lie-and-topological-representations/groups-with-one-irreducible-representation-in-ea/is-irreducible-rep.md)
- [Solvable group](../../../../GroupTheory/soluble-finite-groups/solvable-group.md)
- [Symmetric group](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)

## Proof depends on

- [Cayley–Hamilton identity for $2 \times 2$ matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/mul-self-eq-trace-smul-sub-det-smul-one.md)
- [Maschke's theorem](../../../../RepresentationTheory/finite-group-representations/maschke-s-theorem/maschke-decomposition.md)
- [Order of $\mathrm{PGL}_2$ over a finite field](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/card-proj-gen-lin-group-fin-two.md)
- [Symmetric groups on at most four points are solvable](../../../../GroupTheory/soluble-finite-groups/derived-series-and-solvability/solvability-of-symmetric-and-alternating-groups/symmetric-groups-on-at-most-four-points-are-solvable.md)
- [Order of the general linear group over a finite field](../../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md)
- [An extension of solvable groups is solvable](../../../../GroupTheory/soluble-finite-groups/derived-series-and-solvability/an-extension-of-solvable-groups-is-solvable.md)
- [Determinant and scalars of a mod-three section](determinant-and-scalars-of-a-mod-three-section.md)
- [Nonscalar traces from squares and cubes](nonscalar-traces-from-squares-and-cubes.md)
- [Four lines and the projective image of a complex lift](four-lines-and-the-projective-image-of-a-complex-lift.md)
- [Action of the cyclotomic character on roots of unity](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/ell-adic-cyclotomic-character-spec.md), at the prime three and exponent one.
- A map out of a discrete space is continuous (Mathlib, `continuous_of_discreteTopology`), applied to the finite group with the discrete topology.

## Expansion

Use the determinant and scalar calculation before treating nonscalar traces. In particular, distinguish a scalar from a nonscalar with the same residual trace and determinant. For the lift of $\rho$, use surjectivity to pass from the finite group to the Galois image and use the discrete intermediate group for continuity. For a primitive cube root $\zeta$, the two possible actions on $\zeta$ give opposite signs on $1+2\zeta$, whose square is $-3$. Check the oddness assertion for every complex conjugation.

## Sources

- The statement is derived here.
