# One-eigenvector Lieb–Thirring bound on the line

Let $\gamma > 1/2$, and let $W \ge 0$ almost everywhere be a real function in $L^{\gamma + 1/2}(\mathbb R)$. If $W$ has a [weak eigenvector](weak-eigenvectors-and-spectral-moments-on-the-line.md) at the energy $-k^2$ with $k > 0$, then

$$
k^{2 \gamma} \le C_\gamma \int_{\mathbb R} W^{\gamma + 1/2}, \qquad
C_\gamma = \left( \frac{\gamma - 1/2}{\gamma + 1/2} \right)^{\gamma - 1/2} \frac{\Gamma(\gamma + 1)}{\sqrt \pi\, \Gamma(\gamma + 3/2)} .
$$

The constant is best possible: with $r = (\gamma - 1/2)^{-1}$, the function

$$
W_\gamma(x) = (r + 1) \operatorname{sech}^2(r x)
$$

has the weak eigenvector $u(x) = \operatorname{sech}(r x)^{1/r}$ at the energy $-1$, and $C_\gamma \int_{\mathbb R} W_\gamma^{\gamma + 1/2} = 1$.

## Depends on

- [Weak eigenvectors and moments of negative eigenvalues on the line](weak-eigenvectors-and-spectral-moments-on-the-line.md)

## Proof depends on

- [Convexity via the tangent-plane inequality](../../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convex-on-iff-forall-le-add-fderiv-withi.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The beta integral in terms of the gamma function](../../../special-functions/gamma-function/gamma-beta-relation.md)
- [Local regularity of a weak eigenvector on the line](local-regularity-of-a-weak-eigenvector-on-the-line.md)
- [Logarithmic derivative at the ends of a positivity interval](logarithmic-derivative-at-the-ends-of-a-positivity-interval.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the pointwise statement over the reals.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Interval substitution with a nonnegative derivative](../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/interval-substitution-with-nonnegative-derivative.md)
- [Recurrence of the gamma function](../../../special-functions/gamma-function/gamma-function-recurrence.md)
- [The Gamma function at $r + \tfrac12$ and at $\tfrac12 - r$](../../../sequences-and-series/trigonometric-and-harmonic-series/series-from-n-rlund-s-digamma-identity/gamma-add-half-and-gamma-half-sub-nat.md): second identity at $r=0$ gives $\Gamma(1/2)=\sqrt\pi$.
- [Derivative of the hyperbolic tangent](../../../special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/has-deriv-at-tanh.md)
- [Derivative of the real hyperbolic cosine](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-problem-on-a-rectangle/derivative-of-real-hyperbolic-cosine.md)
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Integral of a decaying exponential on a half-line](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integral-of-a-decaying-exponential-on-a-half-line.md)
- [Integration by parts for two whole-line Sobolev functions](../../../distributions/distributional-derivatives/weak-differentiation-on-the-real-line/integration-by-parts-for-two-whole-line-sobolev-functions.md)
- Convexity of real powers (Mathlib, `convexOn_rpow`).
- [Derivatives and integrals of power laws](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): the derivative formula for positive arguments.
- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- Absolute continuity under Lipschitz composition (Mathlib, `LipschitzOnWith.comp_absolutelyContinuousOnInterval`).

## Expansion

Put $p=\gamma+1/2$. On one positive interval of a real eigenvector, use the tangent to $t^p$ at $p(k^2-w^2)/(p-1)$ when $|w|<k$, with $w=u'/u$. Integrate using a primitive of $(k^2-w^2)_+^{p-1}$ in the variable $w$. Check the normalization against the cited constant and verify equality directly on the hyperbolic profile.

## Sources

- R. L. Frank, D. Gontier and M. Lewin, *The nonlinear Schrödinger equation for orthonormal functions II: application to Lieb–Thirring inequalities*, Comm. Math. Phys. 384 (2021), 1783–1828, <https://doi.org/10.1007/s00220-021-04039-5>, Section 1.1.3 (not read; unverified), for the one-bound-state constant.

The proof does not use this work; the main result is derived here.
