# The arithmetic Frobenius polynomial on torsion at good reduction

Let $W$ be an integral Weierstrass equation with discriminant $\Delta\ne0$, let $n>1$ be an integer, and let $\ell$ be a prime not dividing $n\Delta$. On the geometric $n$-torsion of $W$ over $\mathbb Q$ the Galois action is unramified at $\ell$. At every place over $\ell$, each lift $F$ of arithmetic Frobenius satisfies

$$\det(TI-F\mid W[n])=T^2-a_\ell(W)T+\ell\quad\text{in }(\mathbb Z/n\mathbb Z)[T],$$

where $a_\ell(W)$ is the trace of the reduction over $\mathbb F_\ell$.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- An elliptic Weierstrass equation over a field has nonzero discriminant and conversely (Mathlib, `WeierstrassCurve.IsElliptic`).
- [Frobenius trace](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [The mod-$p$ Galois representation](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Arithmetic Frobenius at a place over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-of-lies-over-prim.md)
- [Unramified action on torsion](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/galois-rep-unramified-at.md)
- [Characteristic polynomial on a free module of rank two](../../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/charpoly-of-finrank-eq-two.md)

## Proof depends on

- [Frobenius coefficients by passing to a larger torsion group](frobenius-coefficients-by-passing-to-a-larger-torsion-group.md)
- [Structure of prime-power torsion](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md), including its conclusion for every level prime to the characteristic.
- [Good model at a valuation subring](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/is-good-model.md)
- [Néron–Ogg–Shafarevich criterion, easy direction](../../reduction-and-integral-models/good-reduction-torsion-unramified.md), since the valuation ring [meets the rationals](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/rat-cast-mem-iff-padic-val-rat-nonneg.md) in the [localization at $\ell$](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/rationals-localized-at-a-prime-as-a-subring-of/localized-at.md).
- [Residue characteristic](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/char-p-residue-field-of-lies-over-prime.md)
- [The residue field is algebraically closed](../../../../RingTheory/valuation-rings/residue-fields-of-valuation-rings/is-alg-closed-residue-field.md)
- [The residue field is algebraic over the prime field](../../../../RingTheory/valuation-rings/residue-fields-of-valuation-rings/algebra-is-algebraic-zmod-residue-field.md)
- [Ellipticity of the reduced model](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/is-elliptic-of-model-map-eq.md)
- [Over algebraically closed fields, reduction is bijective on torsion of order a unit of `O`](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/reduce-torsion-bijective.md)
- [The reduction isomorphism on torsion](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/reduce-torsion-equiv.md) and [its value on points](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/coe-reduce-torsion-equiv.md).
- [Equivariance of reduction](../../torsion-and-galois-representations/unramified-residual-representations-of-weierstra/reduce-point-map.md), for the compatible actions on points.
- [Reduction carries a Frobenius element at `O` to the arithmetic Frobenius](../../reduction-and-integral-models/reduction-of-elliptic-curves/reduce-point-map-of-is-frobenius-at.md), for the action on $W[n]$
- [Invariance of trace and determinant under a linear isomorphism intertwining two maps](../../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/trace-eq-and-det-eq-of-semiconj.md)

## Expansion

At the chosen place both $n$ and $\Delta$ are units. Inertia acts trivially by the easy direction of Néron–Ogg–Shafarevich over $\mathbb Z_{(\ell)}$. For the polynomial, check that the reduction isomorphism is linear over $\mathbb Z/n\mathbb Z$ and intertwines a Frobenius lift with coordinatewise $\ell$th powering. Use the finite-field calculation, without passing to inverse limits.

## Sources

- The statement and argument are derived here.
