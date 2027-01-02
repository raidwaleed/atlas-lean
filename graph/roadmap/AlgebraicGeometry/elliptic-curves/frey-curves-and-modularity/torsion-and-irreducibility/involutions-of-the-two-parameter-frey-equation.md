# Involutions of the two-parameter Frey equation

For $u,v\in\mathbb Q$ with $uv(u+v)\ne0$, the curve

$$E_{u,v}:\quad y^2+xy=x^3+\frac{v-1-u}{4}x^2-\frac{uv}{16}x$$

has discriminant $u^2v^2(u+v)^2/256$. It is elliptic and its points of exact order two over $\overline{\mathbb Q}$ are precisely

$$(0,0),\qquad (u/4,-u/8),\qquad (-v/4,v/8).$$

All three are rational. This computation does not require a Fermat relation.

## Depends on

- [Rational Frey curve](../frey-curves/frey-curve.md), for the specialization to two powers.
- A Weierstrass equation over a field is elliptic when its discriminant is nonzero (Mathlib, `WeierstrassCurve.IsElliptic`).
- [The chord-and-tangent group law](../../weierstrass-equations-and-coordinates/edwards-curves-and-complete-addition-laws/weierstrass-chord-and-tangent-law.md), including the identity at infinity.
- [Order of an element](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), in additive notation.

## Proof depends on

- [The coordinates of the negative point](../../weierstrass-equations-and-coordinates/negation-of-an-affine-weierstrass-point/the-coordinates-of-the-negative-point.md)
- [Nonsingular of Δ ne zero](../../weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/nonsingular-of-ne-zero.md)
- The Weierstrass discriminant in terms of the four $b$-invariants (Mathlib, `WeierstrassCurve.Δ`).
- The roots of the two-torsion polynomial give the abscissas of nonzero points killed by two in characteristic different from two with nonzero discriminant (Mathlib, `WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_iff`).

## Expansion

Check the signs and powers of two against the rational model. Substitute the coefficients into the discriminant. Complete the square with $y+x/2$, retaining all three roots, and use negation to determine the ordinate. The hypothesis excludes each possible coincidence of two roots.

## Sources

- The statement and argument are derived here.
