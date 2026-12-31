# Thermal Coulomb equation by bounded variations

For $d\ge2$, a Borel field $V:\mathbb R^d\to\mathbb R$ and $\theta>0$, let $f$ be a thermal equilibrium density for the Coulomb kernel $g$ and put $d\nu=f\,dx$. If $f>0$ Lebesgue-almost everywhere, then for Lebesgue-almost every $x$,

$$h(x)+V(x)+\theta^{-1}\log f(x)=\mathcal E_\theta(\nu)+\tfrac12 I(\nu),\qquad h(x)=\int g(x-y)\,d\nu(y).$$

## Depends on

- [Thermal equilibrium density for the Coulomb kernel](thermal-equilibrium-density-for-the-coulomb-kernel.md)
- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md): use the two-dimensional sign convention.
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Integrating against a measure with a density](../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): apply separately to the positive and negative parts of signed integrands.
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [An integrable function](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)

## Proof depends on

- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- Mathlib, `MeasureTheory.Integrable.prod_right_ae` and `MeasureTheory.Integrable.integral_prod_left`: the kernel has integrable sections almost everywhere and the section integral is integrable.
- [A product of measures with densities](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/products-of-measures-with-densities/pi-with-density.md): compute the perturbed product measure with respect to $\nu\otimes\nu$.
- [A global big-O bound preserves integrability](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md): use bounded multipliers, assigning finite values on the exceptional null sets.
- [Bounded functions](../../../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/is-bounded-fun.md)
- [Constant functions are integrable on a finite measure space](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [Integrability on a finite-measure set from an almost everywhere bound](../../../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/integrability-on-a-finite-measure-set-from-a-bound.md)
- [The sum of two integrable functions is integrable](../../../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-add.md)
- [Integrability of a constant left multiple](../../../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-const-mul.md)
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Bochner integral under almost everywhere equality](../../../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-unchanged-by-null-modification.md)
- [Real logarithm of a finite product](../../../../../Economics/asset-pricing-and-financial-risk/part-01/asset-and-portfolio-returns/total-log-return-eq-sum.md)
- [Logarithm of a reciprocal](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log-inv.md)
- [Linear upper bound for $\log(1 - x)$](../../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/log-one-sub-le-neg.md): use $x=-s$ and $x=s/(1+s)$ for $s>-1$.
- [Indicator function of a set](../../../../../Algebra/algebraic-identities/indicator-one.md)
- [Measurability of a constant indicator](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/constant-indicator.md)
- [Pointwise product of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md)
- [Pointwise sum of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/sum.md)
- [Pointwise difference of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/difference.md)
- [Composition of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Integral of a nonnegative integrable function](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Absolute continuity between two weighted measures is a support condition](../../../../../MeasureTheory/absolute-continuity-densities/weighted-measure-support/with-density-ac-iff-support-imp.md): compare the densities $1$ and $f$.

## Expansion

Use measurable versions and discard null sets where the section integral or logarithm is not finite. By Fubini and the three finiteness assumptions, $A=h+V+\theta^{-1}\log f$ is integrable for $\nu$. Its mean $c$ is the right side of the equation.

For a bounded measurable $b$ with $\int b\,d\nu=0$ take $f_t=(1+tb)f$ for either sign of $t$ with $|tb|\le1/2$. It has mass one. The field and kernel are still integrable since their multipliers are bounded. For $s>-1$, applying $\log u\le u-1$ to $u=1+s$ and its reciprocal gives

$$0\le(1+s)\log(1+s)-s\le s^2.$$

Thus the entropy is finite and its change is $t\int b\log f\,d\nu$ plus an error between zero and $t^2\int b^2\,d\nu$: the term $t\int b\,d\nu$ vanishes. In the interaction, expand $(1+tb(x))(1+tb(y))$. Symmetry makes the two linear contributions equal, and the quadratic coefficient is finite by boundedness of $b$. Consequently

$$0\le\mathcal E_\theta(f_t\,dx)-\mathcal E_\theta(\nu)\le t\int b A\,d\nu+M t^2,$$

where $M=\theta^{-1}\int b^2\,d\nu+\tfrac12\iint |b(x)b(y)g(x-y)|\,d\nu(x)d\nu(y)$. Taking arbitrarily small $t$ of either sign forces $\int bA\,d\nu=0$. With $E=\{A>c\}$ take $b=\mathbf1_E-\nu(E)$. The integral of $(A-c)_+$ is then zero. Its negative counterpart also has integral zero since $A-c$ has mean zero. Thus $A=c$ almost everywhere for $\nu$, hence also for Lebesgue measure by positivity.

## Sources

- The argument is derived here.
- Mathlib, [`MeasureTheory.Integrable.prod_right_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L249-L251) and [`MeasureTheory.Integrable.integral_prod_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Prod.lean#L334-L339).
