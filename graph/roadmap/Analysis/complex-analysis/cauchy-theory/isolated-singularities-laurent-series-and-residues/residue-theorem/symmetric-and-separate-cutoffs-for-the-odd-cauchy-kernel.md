# Symmetric and separate cutoffs for the odd Cauchy kernel

For $a>0$ put $h(x)=x/(x^2+a^2)$. With $m\in\mathbb R$ the symmetric integral satisfies

$$\lim_{R\to\infty}\frac1{2\pi}\int_{-R}^R h(x)e^{-imx}\,dx=-\frac i2\operatorname{sgn}(m)e^{-a|m|},\qquad \operatorname{sgn}(0)=0.$$

For $m\ne0$ the two integrals on $(-\infty,0]$ and $[0,\infty)$ exist separately as improper integrals. For $m=0$ the unscaled integrals from $-R$ to $0$ and from $0$ to $R$ tend respectively to $-\infty$ and $+\infty$.

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Fourier integral at an inverse continuous character](../../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md): the phase is the inverse character; the improper limit is taken only after integration on a bounded interval.
- [Complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential.md)

## Proof depends on

- [Interval integrability from continuity on the closed segment](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/interval-integrability-from-continuity-on-the-segment.md): there are no real poles.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the numerator $z e^{-imz}$ is holomorphic.
- [Residue of $f/g$ at a simple zero of $g$](../residues/residue-of-a-quotient-at-a-simple-zero.md): at either root $p=\pm ia$, the other factor of the denominator takes value $2p\ne0$. The residue is $p e^{-imp}/(2p)=e^{-imp}/2$.
- [Half-plane residues of a rational Fourier integral](half-plane-residues-of-a-rational-fourier-integral.md): the numerator of the rational factor has degree one and the denominator degree two. For $m>0$ take $-i$ times the residue at $-ia$, for $m<0$ take $i$ times that at $ia$. The theorem includes separate convergence.
- [Subtracting interval integrals at four endpoints](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/subtracting-interval-integrals-at-four-endpoints.md): with the first and third endpoints both $-R$, the second $R$ and the fourth zero, the symmetric integral is the sum of the two finite halves.
- [Exponential damping on an upper semicircle](../residues/semicircle-estimate-and-cauchy-fourier-integral/exponential-damping-on-an-upper-semicircle.md): for a direct arc bound take $M=R/(R^2-a^2)$ when $R>a$. For the lower arc substitute $z=-w$, reversing the upper arc as needed, and use $s=|m|$.
- Mathlib `Real.mul_le_sin`: $2\theta/\pi\le\sin\theta$ for $0\le\theta\le\pi/2$, the chord bound for the damping estimate.
- [Value of the complex exponential at zero](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md): the phase at zero frequency is one.
- [Integral of an odd function over a symmetric interval](../../contour-integrals-over-rectangles/odd-integral-eq-zero.md): the real amplitude is odd, so the symmetric integral at zero vanishes for every $R$.
- [Derivative of the real logarithm of a function](../../../../ordinary-differential-equations/mechanical-and-engineering-models/rocket-ascent-losses/derivative-of-the-real-logarithm-of-a-function.md): $x^2+a^2>0$, so $\tfrac12\log(x^2+a^2)$ has derivative $h(x)$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the right integral at frequency zero is $\tfrac12[\log(R^2+a^2)-\log(a^2)]$ and the left is its negative.
- [Logarithm of a reciprocal](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log-inv.md)
- [The real logarithm tends to negative infinity from the right at zero](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/right-limit-of-log-at-zero.md): apply to $1/(R^2+a^2)$ and negate.

## Expansion

For $m\ne0$ the arc bound is $\pi R/(|m|(R^2-a^2))$, which tends to zero but is not uniform near zero frequency. Equivalently the angular damping is $e^{-|m|R\sin\theta}$: reflect at $\pi/2$ and use the chord bound on the first half. The residues at $ia$ and $-ia$ are $e^{ma}/2$ and $e^{-ma}/2$ respectively. At zero the cancellation is instead a consequence of matching the cutoffs. The logarithmic terms do not have separate finite limits.

## Sources

- The result is derived here.
