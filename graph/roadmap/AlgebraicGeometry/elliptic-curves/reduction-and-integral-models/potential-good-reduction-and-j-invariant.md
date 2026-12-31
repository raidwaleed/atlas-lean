# Potential good reduction and the j-invariant of an elliptic curve

Let $K$ be a field that is complete with respect to a discrete valuation, of any characteristic and with any residue field, and let $R$ be its valuation ring. Let $E$ be an elliptic curve over $K$ with $j$-invariant $j \in K$, that is, $j = c_4^3/\Delta$ for the invariant $c_4$ and the discriminant $\Delta$ of any Weierstrass equation of $E$ over $K$.

For a finite extension $L$ of $K$ let $R_L$ be the valuation ring of the unique extension of the valuation to $L$; it is a discrete valuation ring. One says that $E$ has good reduction over $L$ if the discriminant of a minimal Weierstrass equation of $E$ over $R_L$ is a unit of $R_L$, and that $E$ has potential good reduction if it has good reduction over some finite extension $L$ of $K$.

Then $E$ has potential good reduction if and only if $j \in R$.

## Expansion

If a Weierstrass equation over $R_L$ has a unit as discriminant, then $j = c_4^3/\Delta$ lies in $R_L$ and in $K$, so in $R$. Conversely, let $j \in R$. If the residue characteristic is not $2$, then over a finite extension $E$ has an equation $y^2 = x(x - 1)(x - \lambda)$ with $\lambda \ne 0, 1$, and

$$
2^8 (\lambda^2 - \lambda + 1)^3 - j \lambda^2 (\lambda - 1)^2 = 0.
$$

Since $2$ is a unit, $\lambda$ is integral, and the same equation shows that neither $\lambda$ nor $\lambda - 1$ lies in the maximal ideal. So the discriminant $16 \lambda^2 (\lambda - 1)^2$ is a unit. If the residue characteristic is $2$, then over a finite extension $E$ has an equation $y^2 + \alpha xy + y = x^3$, and

$$
\alpha^3 (\alpha^3 - 24)^3 - j (\alpha^3 - 27) = 0.
$$

So $\alpha$ is integral, and since $3$ is a unit the same equation shows that the discriminant $\alpha^3 - 27$ is a unit. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Silverman's book for the criterion for potential good reduction by the integrality of the $j$-invariant, compare the statement with it and give the place.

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
