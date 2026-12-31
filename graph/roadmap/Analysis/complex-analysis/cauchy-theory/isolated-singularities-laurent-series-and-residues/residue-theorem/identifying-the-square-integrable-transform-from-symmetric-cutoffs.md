# Identifying the square-integrable transform from symmetric cutoffs

Let $f:\mathbb R\to\mathbb C$ be continuous and square integrable for Lebesgue measure. Let $\mathcal F$ be the bounded $L^2$ extension of the integral with phase $e^{-ikx}$ and no prefactor. If, for almost every real $k$, the limit

$$G(k)=\lim_{n\to\infty}\frac1{2\pi}\int_{-n}^{n} f(x)e^{-ikx}\,dx$$

exists along positive integers $n$, then it agrees almost everywhere with $(2\pi)^{-1}\mathcal F f$.

## Depends on

- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Fourier integral at an inverse continuous character](../../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Interval integrability from continuity on the closed segment](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/interval-integrability-from-continuity-on-the-segment.md): $f_n=f\mathbf1_{(-n,n]}$ belongs to $L^1$, and it belongs to $L^2$ since $|f_n|^2\le |f|^2$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): $|f-f_n|^2$ tends pointwise to zero and is dominated by $|f|^2$.
- [$L^p$ convergence through representatives](../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/lp-convergence-through-representatives.md): the vanishing integral of the squared error gives convergence of the classes in $L^2$.
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the transform of each $f_n$ agrees almost everywhere with its integral, and the norm identity applied to $f_n-f$ gives convergence of the transforms in $L^2$.
- Mathlib `MeasureTheory.tendstoInMeasure_of_tendsto_Lp`: norm convergence of these $L^2$ classes gives convergence in measure of their representatives, also on the infinite-measure line.
- [An almost everywhere convergent subsequence from convergence in measure](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/convergence-in-measure/almost-everywhere-subsequence-from-convergence-in-measure.md): choose a subsequence of these representatives converging almost everywhere to the transform of $f$.
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): discard the union of the exceptional sets from the countably many integral identifications.
- [Limits along subsequences](../../../../sequences-and-series/limits-of-real-sequences/subsequence-convergence.md): apply separately to the real and imaginary parts of the cutoff integrals.
- [Uniqueness of a Hausdorff limit](../../../../sequences-and-series/limits-of-real-sequences/unique-limit.md): the complex numbers form a Hausdorff space.

## Expansion

On the resulting full-measure set, the unscaled subsequence has limit both $\mathcal F f(k)$ and $2\pi G(k)$. This argument identifies the class but gives no preferred value at a single jump. It uses convergence of the cutoffs as a hypothesis, not as a consequence of norm convergence.

## Sources

- The result is derived here.
