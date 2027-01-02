# Semistable reduction of elliptic curves over a complete discretely valued field

Let $K$ be a field that is complete with respect to a discrete valuation, of any characteristic and with any residue field, and let $E$ be an elliptic curve over $K$. The valuation extends uniquely to each finite extension $L$ of $K$, and its valuation ring $R_L$ in $L$ is again a discrete valuation ring; let $v_L$ be the normalized valuation of $L$. Let $\Delta$ and $c_4$ be the discriminant and the invariant $c_4$ of a minimal Weierstrass equation of $E$ over $R_L$. One says that $E$ has good reduction over $L$ if $v_L(\Delta) = 0$, and multiplicative reduction over $L$ if $v_L(\Delta) > 0$ and $v_L(c_4) = 0$.

Then there is a finite extension $L$ of $K$ over which $E$ has good reduction or multiplicative reduction.

The page [Semistable reduction theorem for abelian varieties](../../abelian-varieties/semistable-reduction-theorem.md) treats abelian varieties, in terms of Néron models.

## Expansion

If the residue characteristic is not $2$, then over a finite extension $E$ has an equation $y^2 = x(x - 1)(x - \lambda)$ with $\lambda \ne 0, 1$. If $\lambda$ is not integral, then, after a square root of $\lambda$ is adjoined, a scaling of the coordinates replaces $\lambda$ by $1/\lambda$. So let $\lambda$ be integral. The discriminant is $16 \lambda^2 (\lambda - 1)^2$ and $c_4 = 16(\lambda^2 - \lambda + 1)$, so $c_4$ is a unit whenever the discriminant is not. If the residue characteristic is $2$, then over a finite extension $E$ has a point of order three and an equation $y^2 + \alpha xy + y = x^3$, with discriminant $\alpha^3 - 27$ and $c_4 = \alpha(\alpha^3 - 24)$. If $\alpha$ is integral, the equation shows the claim directly. If not, replace $(x, y)$ by $(\alpha^2 x, \alpha^3 y)$; the new equation $y^2 + xy + \alpha^{-3} y = x^3$ is integral and its $c_4 = 1 - 24 \alpha^{-3}$ is a unit. An integral equation for which the discriminant or $c_4$ is a unit is minimal. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Silverman's book for the semistable reduction theorem for elliptic curves, compare the statement with it and give the place.

## Depends on

- [Reduction of a minimal Weierstrass equation](../../../NumberTheory/arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/reduction-of-a-minimal-weierstrass-equation.md)
- [Existence of a minimal Weierstrass equation over a discrete valuation ring](../../../NumberTheory/arithmetic-geometry/birch-and-swinnerton-dyer-conjecture/invariants-and-conjecture/minimal-weierstrass-equation-over-a-dvr.md)

## Proof depends on

- [Variable change towards Legendre form](../weierstrass-equations-and-coordinates/legendre-modulus-of-a-weierstrass-curve/legendre-variable-change.md)
- [Normalization of a flex to Deuring form](../weierstrass-equations-and-coordinates/level-three-modulus-and-the-deuring-form/deuring-variable-change-smul.md)
- [Flex form and the third division polynomial](../weierstrass-equations-and-coordinates/level-three-modulus-and-the-deuring-form/flex-form-eq-neg-eval.md), for a flex over a finite extension
- [Discriminant of the Deuring form](../weierstrass-equations-and-coordinates/level-three-modulus-and-the-deuring-form/deuring-curve-2.md)

## Sources

- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd edition, Graduate Texts in Mathematics 106, Springer, 2009 (not read; unverified).
