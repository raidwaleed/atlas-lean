# An inertia-fixed point of order three at nodal reduction

Let $W$ be an integral Weierstrass equation with $\Delta\ne0$. Let $\ell\ne3$ be a prime dividing $\Delta$ but not $c_4$. At every valuation subring $A$ of $\overline{\mathbb Q}$ over $\ell$, the inertia group fixes a point of exact order three on $W(\overline{\mathbb Q})$. This includes $\ell=2$.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- Ellipticity over a field is nonvanishing of the Weierstrass discriminant (Mathlib, `WeierstrassCurve.IsElliptic`).
- [Galois action on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)
- [Order of an element](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [Residue characteristic above a rational prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/char-p-residue-field-of-lies-over-prime.md)
- [The residue field is algebraically closed](../../../../RingTheory/valuation-rings/residue-fields-of-valuation-rings/is-alg-closed-residue-field.md)
- [Existence of a singular affine point](../../weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/exists-singular-of-eq-zero.md)
- [The formula for $c_4$ at a singular point](../../weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/c-eq-of-singular.md)
- [Tangent numerator](../../weierstrass-equations-and-coordinates/level-three-modulus-and-the-deuring-form/tangent-slope-num.md)
- [The ordinate derivative](../../weierstrass-equations-and-coordinates/level-three-modulus-and-the-deuring-form/deuring-a.md)
- [Flex form](../../weierstrass-equations-and-coordinates/level-three-modulus-and-the-deuring-form/flex-form.md)
- [The third division polynomial and flex form](../../weierstrass-equations-and-coordinates/level-three-modulus-and-the-deuring-form/flex-form-eq-neg-eval.md)
- [The square of the second division polynomial](../../torsion-and-galois-representations/a-univariate-formula-for-the-squared-second-divi/the-square-of-the-second-division-polynomial.md)
- [Monic polynomials over a valuation subring of an algebraically closed field](../../../../RingTheory/valuation-rings/residue-fields-of-valuation-rings/exists-root-mem-of-monic.md), applied successively after removing linear factors.
- [Integral ordinates above an integral abscissa](../../reduction-and-integral-models/y-mem-valuation-subring-of-x-mem.md)
- [Nonsingularity at nonzero discriminant](../../weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/nonsingular-of-ne-zero.md)
- [Torsion detected by the division polynomial](../../../not-yet-classified/smul-some-eq-zero-iff.md), with the third polynomial in the abscissa alone (Mathlib, `WeierstrassCurve.ψ_three`).
- [The linear Galois action is the action on points](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-linear-map-apply.md)
- [Order divides an annihilating exponent](../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)

## Expansion

At a singular point $(x_0,y_0)$ the translated third division polynomial reduces to $X^3(3X+b_2+12x_0)$. The simple root gives an abscissa with a unique lift among the roots. Its ordinate equation has distinct residual roots since the square of the ordinate derivative is $\Psi_3'/3$ there. Inertia must preserve each of these residues separately.

## Sources

- The statement and argument are derived here.
