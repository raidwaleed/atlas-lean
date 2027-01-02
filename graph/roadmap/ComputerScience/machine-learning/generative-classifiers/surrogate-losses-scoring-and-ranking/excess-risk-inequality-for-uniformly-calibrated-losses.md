# Steinwart's inequality between excess risks for uniformly calibrated losses

The excess risk of a bounded target loss is at most a function of the excess risk of the surrogate loss, and this function tends to zero at zero if the surrogate loss is uniformly calibrated.

Let $\mathcal X$ be a measurable space and $\mathcal Y$ a Polish space. Let $L$ and $L_{\mathrm{tar}}$ be losses on $\mathcal Y\times\mathbb R$ with $L_{\mathrm{tar}}\le B$ for a real number $B>0$. Let $\mathcal Q$ be a nonempty set of Borel probability measures $Q$ on $\mathcal Y$ with finite [minimal inner risk](inner-risks-and-calibration-functions.md) $\mathcal C^*_{L,Q}$, and let $\delta=\delta_{\mathcal Q}$ be the uniform calibration function over $\mathcal Q$. For $u\in[0,B]$ let

$$
\check\delta(u)=\sup\big\{au+b:\ a,b\in\mathbb R,\ av+b\le\delta(v)\text{ for every }v\in[0,B]\big\}\in[0,\infty],
$$

which is the value at $u$ of the [Fenchel biconjugate](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-biconj.md) of the function on $\mathbb R$ that equals $\delta$ on $[0,B]$ and $\infty$ elsewhere, and for $r\in[0,\infty]$ let

$$
\check\delta^{-1}(r)=\sup\{u\in[0,B]:\ \check\delta(u)\le r\}.
$$

Let $\mu$ be a probability measure on $\mathcal X$ and $\kappa$ a Markov kernel from $\mathcal X$ to $\mathcal Y$ with $\kappa(x)\in\mathcal Q$ for $\mu$-almost every $x$, and let $P=\mu\otimes\kappa$. Let $\mathcal R_{L,P}(f)$ and $\mathcal R^*_{L,P}$ be the [risk of a measurable function and the minimal risk](minimal-risk-is-the-integral-of-minimal-inner-risks.md), and suppose that $\mathcal R^*_{L,P}<\infty$.

1. For every measurable $f\colon\mathcal X\to\mathbb R$,

    $$
    \mathcal R_{L_{\mathrm{tar}},P}(f)-\mathcal R^*_{L_{\mathrm{tar}},P}\le\check\delta^{-1}\big(\mathcal R_{L,P}(f)-\mathcal R^*_{L,P}\big).
    $$

2. If $L$ is uniformly $L_{\mathrm{tar}}$-calibrated over $\mathcal Q$, then $\check\delta(u)>0$ for every $u\in(0,B]$, and $\check\delta^{-1}(r)\to0$ as $r\to0$ from above.

So for a uniformly calibrated $L$, measurable functions $f_n$ with $\mathcal R_{L,P}(f_n)\to\mathcal R^*_{L,P}$ satisfy $\mathcal R_{L_{\mathrm{tar}},P}(f_n)\to\mathcal R^*_{L_{\mathrm{tar}},P}$, at a rate that depends only on $\delta$ and $B$.

The space $\mathcal Y$ need not be Polish. With the other assumptions as above, items 1 and 2 hold for every measurable space $\mathcal Y$ and every such class $\mathcal Q$ of probability measures on it, for all distributions $P=\mu\otimes\kappa$ with conditionals in the class and all measurable $f$.

## Depends on

- [Inner risks, calibration functions and calibrated losses](inner-risks-and-calibration-functions.md)
- [The minimal risk is the integral of the minimal inner risks](minimal-risk-is-the-integral-of-minimal-inner-risks.md)
- [Fenchel biconjugate](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-biconj.md)

## Proof depends on

- [A loss is calibrated exactly when its calibration function is positive](calibration-iff-positive-calibration-function.md)
- [The minimal risk is the integral of the minimal inner risks](minimal-risk-is-the-integral-of-minimal-inner-risks.md)
- [Completion of a measure](../../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md)
- [Additivity of the integral when one function is measurable](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)
- [Lower integral of a finite constant multiple](../../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/lower-integral-of-a-finite-constant-multiple.md)
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Fenchel conjugate](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md), for the description of $\check\delta$ as a biconjugate

## Expansion

A good expansion treats the two items apart. For item 1 it integrates each affine function below $\delta$ along the excess inner risks, which needs no measurability of the calibration function in the input. For item 2 it gives, for each $\varepsilon\in(0,B]$, an affine function below $\delta$ that is positive on $(\varepsilon,B]$.

## Related topics

- [Power bounds for excess classification risk](margin-loss-comparison/power-bounds.md)
- [The psi-transform bound on excess classification risk](margin-loss-comparison/excess-risk-bound.md)
- [The calibration function of a margin loss and the ψ-transform](calibration-function-of-a-margin-loss-and-the-psi-transform.md)

## Sources

- I. Steinwart, *How to compare different loss functions and their risks*, Constructive Approximation 26(2) (2007), Sections 2–3, <https://doi.org/10.1007/s00365-006-0662-3>, for the calibration function, uniform calibration and the comparison of risks through the biconjugate.
- The statement in this form and its proof are derived here.
