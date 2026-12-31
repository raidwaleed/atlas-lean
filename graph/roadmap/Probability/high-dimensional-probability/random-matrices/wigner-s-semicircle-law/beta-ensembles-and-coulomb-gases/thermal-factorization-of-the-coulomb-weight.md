# Thermal factorization of the Coulomb weight

Let $d\ge2$, $N\ge1$ be integers, $\beta>0$ and $\theta=\beta N^{2/d}$. For a Borel field $V:\mathbb R^d\to\mathbb R$ let $f$ be a thermal equilibrium density, positive almost everywhere, and $\nu=f\,dx$. With the Coulomb kernel $g$, write

$$H_N(X)=\tfrac12\sum_{i\ne j}g(x_i-x_j)+N\sum_i V(x_i)$$

for $X=(x_1,\ldots,x_N)$. Set $a=N^{1/d}$, $d\mu(y)=f(y/a)\,dy$ and use the off-diagonal energy $F$ and correction $s_d(N)$ of the dilation formula. For distinct points $x_i$ at which $0<f(x_i)<\infty$ and the thermal equation holds with finite potential,

$$\exp\bigl(-\beta N^{2/d-1} H_N(X)\bigr)=\exp\bigl(-N\theta\mathcal E_\theta(\nu)+\beta s_d(N)\bigr)\exp\bigl(-\beta F(aX,\mu)\bigr)\prod_{i=1}^N f(x_i).$$

## Depends on

- [Thermal equilibrium density for the Coulomb kernel](thermal-equilibrium-density-for-the-coulomb-kernel.md)
- [Thermal Coulomb equation by bounded variations](thermal-coulomb-equation-by-bounded-variations.md)
- [Dilation of the off-diagonal Coulomb energy](dilation-of-the-off-diagonal-coulomb-energy.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Complex exponential in real coordinates](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): use the real axis.
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Integrating against a measure with a density](../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): apply separately to the positive and negative parts of signed integrands.

## Proof depends on

- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- Mathlib, `MeasureTheory.integral_smul_measure`: each occurrence of the background $N\nu$ contributes a factor $N$.
- [Real power with a sum exponent](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-add.md)
- [Real power with exponent one](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-one.md)
- [Addition law for the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): use real arguments.
- [Real logarithm of a finite product](../../../../../Economics/asset-pricing-and-financial-risk/part-01/asset-and-portfolio-returns/total-log-return-eq-sum.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Expansion

Put $h(x)=\int g(x-y)\,d\nu(y)$. Subtracting the off-diagonal energy cancels the ordered pair sum:

$$H_N(X)-F(X,N\nu)=N\sum_i\bigl(V(x_i)+h(x_i)\bigr)-\tfrac12N^2 I(\nu).$$

Insert the thermal equation. Its constant contains $I(\nu)/2$, cancelling the last term and leaving

$$N^2\mathcal E_\theta(\nu)-\frac N\theta\sum_i\log f(x_i).$$

Multiply by $-\beta N^{2/d-1}=-\theta/N$, apply the dilation formula to the remaining energy and exponentiate. In particular each density occurs to the first power. This is a global pointwise identity for the unnormalized weight, not an estimate for a localized electric energy.

## Sources

- The argument is derived here.
- Mathlib, [`MeasureTheory.integral_smul_measure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1058-L1059).
