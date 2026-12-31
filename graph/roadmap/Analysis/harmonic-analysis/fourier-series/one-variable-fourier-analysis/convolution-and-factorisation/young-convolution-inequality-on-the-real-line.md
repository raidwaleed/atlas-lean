# Young's convolution inequality on the real line

Let $1 \le p, q, r \le \infty$ with

$$\frac1p + \frac1q = 1 + \frac1r,$$

where $1/\infty = 0$. Let $f, g : \mathbb{R} \to \mathbb{C}$ be Lebesgue measurable with $\|f\|_p < \infty$ and $\|g\|_q < \infty$. All norms are those of the [Lebesgue spaces](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for Lebesgue measure on $\mathbb{R}$, and $\|\cdot\|_\infty$ is the essential supremum of the absolute value. Then for almost every $x \in \mathbb{R}$ the function $y \mapsto f(y)\,g(x - y)$ is Lebesgue integrable on $\mathbb{R}$, and the function $f * g$ defined by

$$(f * g)(x) = \int_{\mathbb{R}} f(y)\,g(x - y)\,dy$$

at these $x$, and by $0$ at the others, is Lebesgue measurable and satisfies

$$\|f * g\|_r \le \|f\|_p\,\|g\|_q.$$

## Expansion

If $r = \infty$, then $1/p + 1/q = 1$, and Hölder's inequality gives the bound at every $x$.

If $r < \infty$, then $1/p - 1/r = 1 - 1/q \ge 0$ and $1/q - 1/r = 1 - 1/p \ge 0$, so $p$ and $q$ are finite and at most $r$. For all $x$ and $y$,

$$|f(y)|\,|g(x - y)| = \big(|f(y)|^p\,|g(x - y)|^q\big)^{1/r}\;\big(|f(y)|^p\big)^{1/p - 1/r}\;\big(|g(x - y)|^q\big)^{1/q - 1/r},$$

where a factor with exponent $0$ is left out. The three exponents $1/r$, $1/p - 1/r$ and $1/q - 1/r$ have sum $1$. Hölder's inequality, used at most twice, bounds the integral $H(x) = \int_{\mathbb{R}} |f(y)|\,|g(x - y)|\,dy$ by the product of the powers $1/r$, $1/p - 1/r$ and $1/q - 1/r$ of the integrals of the three functions in brackets. So

$$H(x)^r \le \|f\|_p^{r - p}\,\|g\|_q^{r - q} \int_{\mathbb{R}} |f(y)|^p\,|g(x - y)|^q\,dy,$$

where again a factor with exponent $0$ is left out. By Tonelli's theorem and the translation invariance of Lebesgue measure, the integral of the right side in $x$ is $\|f\|_p^r\,\|g\|_q^r$. So $H$ is finite almost everywhere, and $|f * g| \le H$ gives the inequality. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lieb and Loss's book for Young's inequality, compare the statement with it, the endpoint exponents included, and give the place.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Hölder's inequality with an essentially bounded factor](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md): for $r = \infty$ when one of $p$ and $q$ is $\infty$.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Almost everywhere strong measurability of the convolution integrand on the product](../../../../../MeasureTheory/integration/convolution/aestrongly-measurable-convolution-integrand.md): the function to which Tonelli's theorem is applied.
- [Invariance of the lower Lebesgue integral under $x \mapsto g - x$](../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/lintegral-sub-left-eq-self.md)
- [Invariance of the lower Lebesgue integral under $x \mapsto x - g$](../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/lintegral-sub-right-eq-self.md)
- [Almost everywhere measurability of the convolution of nonnegative functions](../../../../../MeasureTheory/integration/convolution/aemeasurable-lconvolution.md): for the function $H$.
- [A nonnegative function with finite integral is finite almost everywhere](../../../../../Probability/concentration-inequalities/markov-s-inequality/ae-lt-top.md): applied to $H^r$.
- [Almost everywhere strong measurability of a convolution](../../../../../MeasureTheory/integration/convolution/aestrongly-measurable-convolution.md): for the function $f * g$.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Related topics

- [Young's inequality for the convolution of an integrable and a square-integrable function on the real line](../../../fourier-transform/convolution-operators-with-integrable-kernels/young-s-inequality-for-l1-and-l2-convolution.md): the case in which one exponent is $1$ and the other two are $2$.
- [Young's convolution bound for an integrable kernel](../../../../potential-theory/harmonic-extension-to-a-half-space/young-lp-l1-convolution-bound.md): real functions on $\mathbb{R}^n$, one of them integrable.
- [Young's convolution inequality on a finite abelian group](../../../discrete-fourier-analysis/young-s-convolution-inequality-on-finite-groups/young-convolution-finite-group.md)

## Sources

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., American Mathematical Society, 2001 (not read; unverified).
