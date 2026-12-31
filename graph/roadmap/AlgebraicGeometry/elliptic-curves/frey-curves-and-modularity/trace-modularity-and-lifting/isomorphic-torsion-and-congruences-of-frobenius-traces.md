# Isomorphic torsion and congruences of Frobenius traces

Let $W$ and $W'$ be Weierstrass equations over $\mathbb Z$ with discriminants $\Delta,\Delta'\ne0$. For a prime $\ell\nmid\Delta$ let $a_\ell(W)=\ell+1-\#W(\mathbb F_\ell)$ be the [Frobenius trace](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md) of the reduction of $W$ modulo $\ell$, and for an integer $n\ge1$ let $W[n]$ be the group of the points of $W$ over $\overline{\mathbb Q}$ that are killed by $n$, with its [Galois action](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md).

1. If $W[n]$ and $W'[n]$ are isomorphic as modules over $\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$, then $a_\ell(W)\equiv a_\ell(W')\pmod n$ for every prime $\ell\nmid n\Delta\Delta'$.
2. Let $p$ be a prime such that $W[p]$ is irreducible, that is, it has no Galois-stable subgroup other than $0$ and $W[p]$. If $a_\ell(W)\equiv a_\ell(W')\pmod p$ for all but finitely many primes $\ell\nmid p\Delta\Delta'$, then $W[p]$ and $W'[p]$ are isomorphic as Galois modules.

So for irreducible $W[p]$ the congruences for all but finitely many $\ell$ imply those for all $\ell\nmid p\Delta\Delta'$, and they imply that $W'[p]$ is irreducible.

## Depends on

- [Frobenius trace](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [The mod-$p$ Galois representation](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- An elliptic Weierstrass equation over a field has nonzero discriminant and conversely (Mathlib, `WeierstrassCurve.IsElliptic`).
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Congruence modulo an integer](../../../../GroupTheory/group-basics/congruence-modulo.md)
- [Torsion as a discrete Galois module](../../torsion-and-galois-representations/point-top-rep/galois-torsion.md)

## Proof depends on

- [The quadratic relation for Frobenius on an elliptic curve](../../elliptic-curves-over-finite-fields/supersingular-elliptic-curves/frobenius-quadratic-relation.md)
- [Over algebraically closed fields, reduction is bijective on torsion of order a unit of `O`](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/reduce-torsion-bijective.md)
- [Cayley–Hamilton identity for $2 \times 2$ matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/mul-self-eq-trace-smul-sub-det-smul-one.md)
- [Composition, sum and double-dual rules for dual isogenies](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/properties-of-the-dual-isogeny.md)
- [The kernel of a nonzero isogeny has order its separable degree](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)
- [Chebotarev density theorem](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/chebotarev-density-theorem.md)
- [Semisimple representations with the same characteristic polynomials are isomorphic](../../../../NumberTheory/algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/proof-of-realizability-over-a-finite-subfield/semisimple-representations-with-equal-characteristic-polynomials-are-isomorphic.md)
- [Reduction carries a Frobenius element at `O` to the arithmetic Frobenius](../../reduction-and-integral-models/reduction-of-elliptic-curves/reduce-point-map-of-is-frobenius-at.md), for the action on $W[n]$
- [A local intertwiner gives a trace congruence](a-local-intertwiner-gives-a-trace-congruence.md)
- [Recognizing an irreducible plane by Frobenius polynomials](recognizing-an-irreducible-plane-by-frobenius-polynomials.md)
- [The arithmetic Frobenius polynomial on torsion at good reduction](arithmetic-frobenius-polynomial-on-torsion-at-good-reduction.md)
- [Structure of prime-power torsion](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md), including its conclusion for every level prime to the characteristic.
- [Existence of a place with a Frobenius lift](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-rat.md)
- [Open stabilizers of points](../../torsion-and-galois-representations/is-open-stabilizer.md)

## Expansion

For the forward implication restrict the isomorphism to one Frobenius lift at each allowed prime. The local calculation works even when Frobenius is scalar on that torsion group.

For the converse use two-dimensionality and continuity at level $p$. The characteristic polynomials from good reduction give $1-a_\ell T+\ell T^2$ in the convention of the irreducible-plane criterion. Thus the determinant terms already agree, even for $p=2$. The criterion gives the isomorphism and irreducibility of the second module. Apply the forward implication again to recover the omitted good primes.

## Sources

- The statement is derived here.
