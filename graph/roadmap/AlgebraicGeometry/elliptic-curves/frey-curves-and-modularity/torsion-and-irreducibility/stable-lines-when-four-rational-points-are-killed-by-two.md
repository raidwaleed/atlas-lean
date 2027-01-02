# Stable lines when four rational points are killed by two

Let $E$ be an elliptic curve over $\mathbb Q$ in Weierstrass form with exactly four rational points killed by two, including zero. Let $p\ge5$ be prime. Then $E(\mathbb Q)$ has no point of order $p$, and $E[p](\overline{\mathbb Q})$ has no nonzero vector fixed by the absolute Galois group of $\mathbb Q$. On any stable $\mathbb F_p$-line the action is by a nontrivial character. This does not assert that a stable line exists.

## Depends on

- A Weierstrass equation over a field is elliptic when its discriminant is nonzero (Mathlib, `WeierstrassCurve.IsElliptic`).
- [The chord-and-tangent group law](../../weierstrass-equations-and-coordinates/edwards-curves-and-complete-addition-laws/weierstrass-chord-and-tangent-law.md), including the identity at infinity.
- [Order of an element](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), in additive notation.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Galois action on elliptic-curve torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)

## Proof depends on

- [Adjoining an odd-order point to four points killed by two](adjoining-an-odd-order-point-to-four-points-killed-by-two.md)
- [At most $16$ rational torsion points on an elliptic curve over $\mathbb{Q}$](../../../../NumberTheory/arithmetic-geometry/mazur-s-torsion-theorem/mazur-torsion-ncard-le.md)
- [Rational points of a Weierstrass curve as Galois invariants](../../torsion-and-galois-representations/range-base-change-eq-fixed-points.md)
- [The order divides every exponent giving the identity](../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md), written for integer multiples.
- The field of rational numbers is [perfect](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md) by characteristic zero (Mathlib, `PerfectField.ofCharZero`).
- Extension of the coordinate field induces an injective homomorphism of point groups (Mathlib, `WeierstrassCurve.Affine.Point.map` and `WeierstrassCurve.Affine.Point.map_injective`).
- [The linear action agrees with the action on points](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-linear-map-apply.md)
- [Galois elements act bijectively](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-linear-map-bijective.md) and [the action respects products](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-linear-map-mul-apply.md).

## Expansion

Check that the bound concerns all rational torsion, not just the largest possible order of one point. Compare $4p$ with $16$, then descend a putative fixed point and reflect its order by injectivity. A nonzero vector on a stable line determines the character by the scalar multiplying that vector.

## Sources

- The statement and argument are derived here.
