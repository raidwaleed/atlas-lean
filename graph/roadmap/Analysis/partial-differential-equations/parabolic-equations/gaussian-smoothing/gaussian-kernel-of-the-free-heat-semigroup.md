# Gaussian kernel of the free heat semigroup on $L^2$

Let $n\ge 1$ be an integer. On complex $L^2(\mathbb R^n)$ with Lebesgue measure, let $H_0=-\Delta$ have domain $H^2(\mathbb R^n)$, with derivatives understood in the weak sense. For every $t>0$ and $u\in L^2(\mathbb R^n)$, the spectral exponential $e^{-tH_0}$ acts by convolution with the heat kernel:

$$
(e^{-tH_0}u)(x)=(4\pi t)^{-n/2}\int_{\mathbb R^n}e^{-|x-y|^2/(4t)}u(y)\,dy
$$

for almost every $x\in\mathbb R^n$, where $|\cdot|$ is the Euclidean norm.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fourier realization of the negative Laplacian](../../../operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): the operator and its domain.
- [Self-adjointness of the free Laplacian](../../../operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the spectral measure of $H_0$, which defines $e^{-tH_0}$.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the function $\lambda\mapsto e^{-t\lambda}$ on the nonnegative spectrum.
- [Fundamental solution of the heat equation](../heat-equation/heat-kernel.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](../../../operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): the symbol $|\xi|^2$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The heat kernel is integrable](../heat-equation/integrable-heat-kernel.md)
- [Convolution kernel of a square-integrable Fourier symbol](../../../operator-theory/integral-and-multiplication/free-laplacian/kernel-of-a-square-integrable-fourier-multiplier.md)
- [Fourier transform of a Gaussian on a real inner product space](../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [$L^1\cap L^2$ agreement for the Fourier transform in arbitrary dimension](../../../function-spaces/fourier-sobolev-spaces/l1-cap-l2-agreement-in-arbitrary-dimension.md)

## Sources

- [Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators* (2nd ed., AMS, Graduate Studies in Mathematics 157, 2014, §7.5, (7.49), p. 202)][teschl2014mathematical]. The text refers to the preceding section rather than giving a separate proof of this formula.

[teschl2014mathematical]: https://doi.org/10.1090/gsm/157
