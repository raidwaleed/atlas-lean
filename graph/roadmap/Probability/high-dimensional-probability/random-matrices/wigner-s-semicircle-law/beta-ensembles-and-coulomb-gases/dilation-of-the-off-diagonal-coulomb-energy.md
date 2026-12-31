# Dilation of the off-diagonal Coulomb energy

For the Coulomb kernel $g$ in dimension $d\ge2$, with $g(0)=+\infty$, let $X=(x_1,\ldots,x_N)$ consist of distinct points in $\mathbb R^d$, $N\ge1$, and let $\nu=f\,dx$ be a probability measure. Put

$$F(X,\lambda)=\tfrac12\sum_{i\ne j}g(x_i-x_j)-\sum_i\int g(x_i-y)\,d\lambda(y)+\tfrac12\iint g(x-y)\,d\lambda(x)d\lambda(y)$$

for a nonnegative background measure $\lambda$ of mass $N$, using ordered pairs and requiring all terms finite. Suppose this holds for $\lambda=N\nu$. For $a=N^{1/d}$, let $aX=(ax_i)_{i=1}^N$ and $d\mu(y)=f(y/a)\,dy$. Then

$$F(aX,\mu)=N^{2/d-1}F(X,N\nu)+s_d(N),\qquad s_d(N)=\begin{cases}\tfrac N4\log N&d=2,\\0&d\ge3.\end{cases}$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Lebesgue measure on $\mathbb R^n$](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md): kernel cases 1 in dimension two and 2 in higher dimensions only, not the field hypotheses or the Hamiltonian normalization.
- [Probability measure](../../../../foundations/probability-measures/is-probability-measure.md)
- [Integrating against a measure with a density](../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): apply separately to the positive and negative parts of signed integrands.
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [An integrable function](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Transporting a measure along a function](../../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Haar measure of a dilate](../../../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md): use the Lebesgue measure case in dimension $d$.
- [Pushforward of a measure with density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-with-density-measurable-equiv.md)
- [Real powers of a positive number are positive](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-pos-of-pos.md)
- [Real power with a product exponent](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-mul.md)
- [Real power with exponent one](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-one.md)
- [Real power with a negated exponent](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-neg.md)
- [Real power with a natural exponent](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-nat-cast.md)
- [Real power of a product](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/mul-rpow.md)
- [Normed vector space](../../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Real logarithm of a finite product](../../../../../Economics/asset-pricing-and-financial-risk/part-01/asset-and-portfolio-returns/total-log-return-eq-sum.md)
- [Cardinality of the Cartesian product of two finite sets](../../../../../SetTheory/finite-sets/cartesian-products-of-finite-families/card-product.md)
- [Counting a finite set by its fibers](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/card-eq-sum-card-fiberwise.md)
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- Mathlib, `MeasureTheory.integral_map` and `MeasureTheory.integral_smul_measure`: substitute in the background integrals and scale their measures.

## Expansion

The map $T(x)=ax$ is a measurable equivalence with inverse $y\mapsto y/a$. The pushforward of $dx$ is $a^{-d}\,dy$, so $\mu=T_*(N\nu)$ and its mass is $N$. After substitution the three terms use $g(az)$ in place of $g(z)$. The point differences are nonzero and the integrability hypotheses exclude zero differences almost everywhere in the integrals.

For $d\ge3$, $g(az)=a^{2-d}g(z)$ gives the stated power of $N$. For $d=2$, $g(az)=g(z)-\log a$; the total coefficient of this constant shift is

$$\tfrac12 N(N-1)-N^2+\tfrac12 N^2=-\tfrac N2.$$

Hence the correction is positive for $N>1$, namely $(N/2)\log a=(N/4)\log N$. These substitutions preserve finiteness, including for $N=1$ when the pair sum is empty.

## Sources

- The argument is derived here.
- Mathlib, [`MeasureTheory.integral_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1087-L1089) and [`MeasureTheory.integral_smul_measure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1058-L1059).
