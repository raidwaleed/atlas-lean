# A Frey curve has no rational point of order p

Let $(a, b, c, p)$ be a [Frey package](../frey-curves/frey-package.md) and let $E$ be its [rational Frey curve](../frey-curves/frey-curve.md), $y^2 + xy = x^3 + a_2 x^2 + a_4 x$.

1. $E$ is an elliptic curve over $\mathbb Q$, and its points of order $2$ are

    $$
    (0, 0), \qquad \Bigl(\frac{a^p}4, -\frac{a^p}8\Bigr), \qquad \Bigl(-\frac{b^p}4, \frac{b^p}8\Bigr),
    $$

    all of them rational.
2. $E(\mathbb Q)$ has no point of order $p$.
3. Hence no nonzero point of $E[p](\overline{\mathbb Q})$ is fixed by all of $\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$. In particular, if $L$ is a Galois-stable line of $E[p](\overline{\mathbb Q})$, then the Galois group acts on $L$ by a nontrivial character.

So of the two possible arrangements for a Galois-stable line of the $p$-torsion of a Frey curve, a trivial action on the line itself never occurs.

## Depends on

- [Frey package](../frey-curves/frey-package.md)
- [Rational Frey curve](../frey-curves/frey-curve.md)
- [Galois action on elliptic-curve torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- A Weierstrass equation over a field is elliptic when its discriminant is nonzero (Mathlib, `WeierstrassCurve.IsElliptic`).
- [Order of an element](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), in additive notation.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)

## Proof depends on

- [At most $16$ rational torsion points on an elliptic curve over $\mathbb{Q}$](../../../../NumberTheory/arithmetic-geometry/mazur-s-torsion-theorem/mazur-torsion-ncard-le.md)
- [The coordinates of the negative point](../../weierstrass-equations-and-coordinates/negation-of-an-affine-weierstrass-point/the-coordinates-of-the-negative-point.md)
- [Nonsingular of Δ ne zero](../../weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/nonsingular-of-ne-zero.md)
- [Rational points of a Weierstrass curve as Galois invariants](../../torsion-and-galois-representations/range-base-change-eq-fixed-points.md)
- [Involutions of the two-parameter Frey equation](involutions-of-the-two-parameter-frey-equation.md)
- [Stable lines when four rational points are killed by two](stable-lines-when-four-rational-points-are-killed-by-two.md)

## Expansion

First compare the statement with the argument for the irreducibility of the Frey representation in J.-P. Serre, *Sur les représentations modulaires de degré 2 de Gal(Q̄/Q)* (Duke Mathematical Journal 54, 1987) (not read; unverified); the place is to be found. A good expansion separates the computation of the points of order $2$ from the count of a subgroup of order $4p$.

Apply the two-parameter calculation with $u=a^p$ and $v=b^p$. Only the check $u+v=c^p\ne0$ needs the Fermat relation. Include the point at infinity to get the four rational points killed by two, and apply the stable-line criterion. This argument uses neither irreducibility nor surjectivity of the residual representation.

## Sources

- The form given here and its proof are derived here.
