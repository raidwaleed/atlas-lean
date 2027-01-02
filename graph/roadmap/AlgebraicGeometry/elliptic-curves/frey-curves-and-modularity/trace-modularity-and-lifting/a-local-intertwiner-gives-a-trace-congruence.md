# A local intertwiner gives a trace congruence

Let $W,W'$ be integral Weierstrass equations of nonzero discriminants $\Delta,\Delta'$. Fix an integer $n\ge1$, a prime $\ell\nmid n\Delta\Delta'$ and one arithmetic Frobenius lift $F$ over $\ell$. If an additive isomorphism $h:W[n]\to W'[n]$ on geometric torsion over $\mathbb Q$ satisfies $h(FP)=Fh(P)$ for all $P$, then

$$a_\ell(W)\equiv a_\ell(W')\pmod n.$$

No compatibility with any other Galois element is required.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- An elliptic Weierstrass equation over a field has nonzero discriminant and conversely (Mathlib, `WeierstrassCurve.IsElliptic`).
- [Frobenius trace](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [The mod-$p$ Galois representation](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Arithmetic Frobenius at a place over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-of-lies-over-prim.md)
- [Congruence modulo an integer](../../../../GroupTheory/group-basics/congruence-modulo.md)

## Proof depends on

- [The arithmetic Frobenius polynomial on torsion at good reduction](arithmetic-frobenius-polynomial-on-torsion-at-good-reduction.md)
- [Invariance of trace and determinant under a linear isomorphism intertwining two maps](../../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/trace-eq-and-det-eq-of-semiconj.md)
- [Characteristic polynomial on a free module of rank two](../../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/charpoly-of-finrank-eq-two.md)

## Expansion

For $n=1$ there is nothing to compare. Otherwise pass from additivity to linearity by integer multiples. Compare the traces using $h$, and read them from the coefficients of $T$ with the same sign convention on both curves.

## Sources

- The statement and argument are derived here.
