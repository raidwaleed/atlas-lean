# Fourier jumps of an odd Cauchy kernel under sine and cosine modulation

For $a>0$ let $h(x)=x/(x^2+a^2)$ and set $H(k)=-\tfrac i2\operatorname{sgn}(k)e^{-a|k|}$, with $\operatorname{sgn}(0)=0$. Use the angular Fourier integral with forward factor $1/(2\pi)$ and phase $e^{-ikx}$. The symmetric improper transforms, taken over $[-R,R]$ as $R\to\infty$, are given at **every** real $k$ by

$$
\widehat h(k)=H(k),\quad
\widehat{h\cos(\beta\cdot)}(k)=\tfrac12[H(k-\beta)+H(k+\beta)],\quad
\widehat{h\sin(\beta\cdot)}(k)=\tfrac1{2i}[H(k-\beta)-H(k+\beta)],\qquad \beta>0.
$$

The two separate one-sided improper integrals exist for the first transform precisely when $k\ne0$, and for either modulated transform precisely when $k\notin\{-\beta,\beta\}$. At each exceptional frequency the displayed value is the midpoint of the two one-sided limits of the displayed formula as the frequency tends to it from above and from below, not the sum of convergent one-sided integrals. These formulas also represent the $L^2$ transforms up to equality almost everywhere. Here the $L^2$ transform of $f\in L^2(\mathbb R)$ is $(2\pi)^{-1}\mathcal F f$, where $\mathcal F$ is the continuous extension to $L^2(\mathbb R)$ of $f\mapsto\int_{\mathbb R}f(x)e^{-ikx}\,dx$ on $L^1(\mathbb R)\cap L^2(\mathbb R)$.

## Depends on

- [Fourier integral at an inverse continuous character](../../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md): the negative phase uses the inverse of the character $x\mapsto e^{ikx}$. Here its integrals on finite intervals are taken before passing to an improper limit; the total Lebesgue integral convention is not used for that limit.
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the operator $\mathcal F$ on $L^2(\mathbb R)$; the $L^2$ transform above is $(2\pi)^{-1}\mathcal F$.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/real-sine.md)
- [Real cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/real-cosine.md)

## Proof depends on

- [Symmetric and separate cutoffs for the odd Cauchy kernel](symmetric-and-separate-cutoffs-for-the-odd-cauchy-kernel.md): apply at $m=k$ and at the two shifted frequencies $m=k\mp\beta$.
- [Complex cosine on the real axis](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md)
- [Complex sine on the real axis](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md)
- [Complex cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md): the two exponential coefficients are both $1/2$.
- [Complex sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md): the coefficients for the positive and negative phases are $1/(2i)$ and $-1/(2i)$.
- [Addition law for the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): multiplication by $e^{\pm i\beta x}$ changes $k$ to $k\mp\beta$.
- [Interval integrability from continuity on the closed segment](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/interval-integrability-from-continuity-on-the-segment.md): all three amplitudes times the phase are continuous on finite intervals.
- [Interval integral of a finite sum](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/interval-integral-of-a-finite-sum.md): expand on each finite interval before passing to any limit.
- [A constant left factor in an interval integral](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/constant-left-factor-in-an-interval-integral.md): pull out the complex coefficients.
- [Regularity of the real exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/cont-diff-exp.md): $H$ is continuous away from zero and has limits $i/2$ on the left and $-i/2$ on the right at zero.
- [Value of the complex exponential at zero](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [Sum of squares of real sine and cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/sine-cosine-squares.md): both real modulators have absolute value at most one.
- [Fourier integral of the reciprocal quadratic](../residues/semicircle-estimate-and-cauchy-fourier-integral/fourier-integral-of-the-reciprocal-quadratic.md): at frequency zero the nonnegative integral of $1/(x^2+a^2)$ is $\pi/a$.
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): exhaust the line by $(-n,n]$ to pass from the improper integral of this positive majorant to its Lebesgue integral.
- [Monotonicity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): each squared amplitude is bounded by $x^2/(x^2+a^2)^2\le 1/(x^2+a^2)$.
- [Identifying the square-integrable transform from symmetric cutoffs](identifying-the-square-integrable-transform-from-symmetric-cutoffs.md): all three symmetric limits exist everywhere, so in particular along the integer cutoffs.

## Expansion

Let $J_I(m)=(2\pi)^{-1}\int_I h(x)e^{-imx}\,dx$ on a finite interval $I$. On that same interval the cosine integral is $[J_I(k-\beta)+J_I(k+\beta)]/2$ and the sine integral is $[J_I(k-\beta)-J_I(k+\beta)]/(2i)$. Taking $I=[-R,R]$ gives both displayed formulas.

Now take the two halves separately. At $k=\beta$ only the first term has zero frequency, and at $k=-\beta$ only the second does, since $\beta>0$. Its coefficient is nonzero in each modulation, and the other term has a finite limit. Thus neither half converges at either exception. Away from the exceptions both terms converge on each half. For the midpoint assertion the zero-frequency term has opposite frequency limits, while the other term is continuous. This is cancellation in the frequency limits, not convergence of the two spatial tails.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=206), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The three transforms are posed as an exercise in the Problems to §§5.1–5.2, Problem 3(b,e,f), printed p. 196. For symmetric versus independent cutoffs of improper integrals see Appendix 5.1.B, pp. 183–184.

- A. Erdélyi (ed.), W. Magnus, F. Oberhettinger and F. G. Tricomi, *Tables of Integral Transforms*, Vol. I, McGraw–Hill (1954): §2.2(15), p. 65, for the unmodulated sine transform; §2.6(25), p. 81, for cosine modulation; §1.6(3), p. 19, for sine modulation. These entries give the displayed transforms away from exceptional frequencies after adjusting for parity and normalization.

The main result here concerns the exceptional-frequency values, one-sided convergence, midpoint values and the square-integrable transform. The main result is derived here.
