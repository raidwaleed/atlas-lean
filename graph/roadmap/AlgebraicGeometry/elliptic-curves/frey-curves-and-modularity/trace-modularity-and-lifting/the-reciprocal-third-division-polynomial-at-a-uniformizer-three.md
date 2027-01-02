# The reciprocal third division polynomial when three is a uniformizer

Let $R$ be a Henselian discrete valuation ring of characteristic zero with fraction field $K$ and normalized additive valuation $v$ such that $v(3)=1$. Let $W$ be an integral Weierstrass equation over $R$ with $\Delta\ne0$ and at least one of $\Delta,c_4$ a unit. Put

$$f(X)=3X^4+b_2X^3+3b_4X^2+3b_6X+b_8,\qquad G(X)=4X^3+b_2X^2+2b_4X+b_6.$$

If $b_2$ is not a unit, $f$ has no root in $K$. If $b_2$ is a unit, $f$ has a root $x\in K$ with $v(x)=-1$ and $v(G(x))=-3$. In particular the two geometric points above this abscissa have order three, but neither is defined over $K$.

## Depends on

- [Discrete valuation ring](../../../../RingTheory/valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)
- [Uniformizer](../../../../RingTheory/valuation-rings/discrete-valuation-rings/uniformizer.md)
- [Henselian local ring](../../../../RingTheory/valuation-rings/henselian-local-ring-criteria/henselian-local-ring.md)
- Ellipticity over a field is nonvanishing of the discriminant (Mathlib, `WeierstrassCurve.IsElliptic`).
- [The third division polynomial](../../weierstrass-equations-and-coordinates/level-three-modulus-and-the-deuring-form/flex-form-eq-neg-eval.md)
- [The square of the second division polynomial](../../torsion-and-galois-representations/a-univariate-formula-for-the-squared-second-divi/the-square-of-the-second-division-polynomial.md)
- [Order of an element](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [Ideals and additive exponents in a discrete valuation ring](../../../../RingTheory/valuation-rings/discrete-valuation-rings/ideals-as-powers.md)
- The formulas for $c_4$, $\Delta$ and $4b_8$ (Mathlib, `WeierstrassCurve.c₄`, `WeierstrassCurve.Δ` and `WeierstrassCurve.b_relation`).
- [Lifting a simple root, including for nonmonic polynomials](../../../../RingTheory/valuation-rings/henselian-local-ring-criteria/polynomial-lifting-criteria.md)
- [Nonsingularity when the discriminant is nonzero](../../weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/nonsingular-of-ne-zero.md)
- [Torsion detected by division polynomials](../../../not-yet-classified/smul-some-eq-zero-iff.md), with the third polynomial depending only on the abscissa (Mathlib, `WeierstrassCurve.ψ_three`).
- [Coordinates of the negative point](../../weierstrass-equations-and-coordinates/negation-of-an-affine-weierstrass-point/the-coordinates-of-the-negative-point.md)
- [Order divides every annihilating exponent](../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)

## Expansion

Work with $h(T)=3+b_2T+3b_4T^2+3b_6T^3+b_8T^4$. For a nonunit $b_2$, first check that $b_8$ is a unit. This excludes integral roots of $f$; reduction of $h$ modulo nine on $3R$ excludes the rest. For a unit $b_2$, lift the simple root zero of $\bar h$. The lift lies in $3R$ but not $9R$. Evaluate $G$ at its inverse and compare the odd valuation with the square of the ordinate derivative.

## Sources

- The statement and argument are derived here.
