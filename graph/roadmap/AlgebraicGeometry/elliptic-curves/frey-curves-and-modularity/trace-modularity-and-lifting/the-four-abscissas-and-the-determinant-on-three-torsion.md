# The four abscissas and the determinant on three-torsion

Let $W/\mathbb Q$ be an elliptic Weierstrass curve of discriminant $\Delta$. Choose one nonzero point from each line of $W[3](\overline{\mathbb Q})$, and denote their abscissas by $x_1,\ldots,x_4$. Then

$$\left(\prod_{i<j}(x_j-x_i)\right)^2=-\frac{\Delta^2}{27}.$$

The determinant of the Galois action on this plane is the mod-three cyclotomic character.

## Depends on

- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- Ellipticity over a field is nonvanishing of the Weierstrass discriminant (Mathlib, `WeierstrassCurve.IsElliptic`).
- [Galois action on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Determinant character on torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-det-hom.md)
- [Cyclotomic action on roots of unity](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/ell-adic-cyclotomic-character-spec.md), reduced modulo three.

## Proof depends on

- [Structure of prime-power torsion](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)
- [The linear Galois action is the action on points](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-linear-map-apply.md)
- [Coordinates of the negative point](../../weierstrass-equations-and-coordinates/negation-of-an-affine-weierstrass-point/the-coordinates-of-the-negative-point.md)
- [Torsion detected by the division polynomial](../../../not-yet-classified/smul-some-eq-zero-iff.md), with the third polynomial in the abscissa alone (Mathlib, `WeierstrassCurve.ψ_three`).
- [The third division polynomial and flex form](../../weierstrass-equations-and-coordinates/level-three-modulus-and-the-deuring-form/flex-form-eq-neg-eval.md)
- [The square of the second division polynomial](../../torsion-and-galois-representations/a-univariate-formula-for-the-squared-second-divi/the-square-of-the-second-division-polynomial.md)
- The relation among the $b$-invariants and the discriminant of the cubic for two-torsion (Mathlib, `WeierstrassCurve.b_relation` and `WeierstrassCurve.twoTorsionPolynomial_discr`).
- Discriminant of a cubic from its three roots (Mathlib, `Cubic.discr_eq_prod_three_roots`).
- [The discriminant as a symmetric function of the roots](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/discriminant.md), for the monic polynomial $G/4$.
- [Vandermonde determinant](../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md)
- [Sign of a permutation](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md)
- [Sign of a cycle](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-cycle.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Expansion

Put $f=\Psi_3$ and $G=4X^3+b_2X^2+2b_4X+b_6$. Compare the product of $G$ over the roots of $f$ with the product of $f$ over the roots of $G$, keeping both leading coefficients. Use $f'=3G$ and $16f=2GG''-(G')^2$. The sign of the four-line permutation is the determinant, as can be checked on row operations. Compare its action on the product of differences with the action on $1+2\zeta_3$.

## Sources

- The statement and argument are derived here.
