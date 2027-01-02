# Fourier integral for the free cutoff kernel on the line

Let $E>0$, $k=\sqrt E$ and $P_E=\mathbf 1_{[0,E)}(H_0)$, where $H_0=-d^2/dx^2$ has domain $H^2(\mathbb R)$ in complex $L^2(\mathbb R,dx)$. Its convolution kernel has the continuous representative

$$
K_E(s)=\frac{1}{2\pi}\int_{-k}^{k}e^{i\xi s}\,d\xi
\qquad(s\in\mathbb R).
$$

In particular, $K_E\in L^2(\mathbb R,dx)$ and for every $f\in L^2(\mathbb R,dx)$ the function

$$
x\longmapsto\int_{\mathbb R}K_E(x-y)f(y)\,dy
$$

is a continuous representative of $P_E f$, with absolute convergence for every $x\in\mathbb R$.

## Depends on

- [Fourier representation of the free energy projection on the line](free-energy-projection-in-fourier-coordinates.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Complex exponential in real coordinates](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)

## Proof depends on

- [Fourier representation of the free energy projection on the line](free-energy-projection-in-fourier-coordinates.md): $\widehat{P_Ef}=\mathbf 1_{(-k,k)}\widehat f$, with the unitary transform $\widehat f(\xi)=(2\pi)^{-1/2}\int e^{-ix\xi}f(x)\,dx$.
- [Fourier multiplier on its maximal $L^2$ domain](../../../operator-theory/integral-and-multiplication/free-laplacian/fourier-multiplier-on-its-maximal-domain.md): so $P_E$ is the multiplier $T_m$ with $m=\mathbf 1_{(-k,k)}$; as $m$ is bounded, its domain is all of $L^2$.
- [Convolution kernel of a square-integrable Fourier symbol](../../../operator-theory/integral-and-multiplication/free-laplacian/kernel-of-a-square-integrable-fourier-multiplier.md): $P_Ef$ has the continuous representative $x\mapsto(2\pi)^{-1/2}\int\check m(x-y)f(y)\,dy$, where $\check m=\mathcal F^{-1}m\in L^2$.
- [Angular-frequency Fourier transform in square mean](../../../harmonic-analysis/modulation-spaces-and-uncertainty/angular-frequency-fourier-transform-in-square-mean.md): the unitary transform $\mathcal F$ on $L^2$ is the $L^2$ extension of $(2\pi)^{-1/2}\int e^{-ix\xi}f(x)\,dx$ from Schwartz functions.
- [Fourier inversion formula](../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): on Schwartz functions, the inverse of the unitary transform is $\mathcal F^{-1}g(s)=(2\pi)^{-1/2}\int e^{is\xi}g(\xi)\,d\xi=(\mathcal Fg)(-s)$, after the substitution $\xi=2\pi w$.
- [Fourier transform of a dilation](../../../harmonic-analysis/fourier-transform/fourier-transform-of-dilations/fourier-comp-mul-left.md): the scalar-dilation formula for the substitution $\xi=2\pi w$ between the $2\pi$-normalised inversion formula and the angular-frequency one.
- Extending $\mathcal F^{-1}=R\mathcal F$, with $Rh(s)=h(-s)$, from Schwartz functions to $L^2$: Schwartz functions are dense in $L^2$ (Mathlib, `SchwartzMap.denseRange_toLpCLM`), and $R$ is an isometry of $L^2$, as reflection preserves Lebesgue measure (Mathlib, `MeasureTheory.Measure.measurePreserving_neg`, `MeasureTheory.Lp.compMeasurePreservingₗᵢ`), so both sides are bounded and agree on a dense subspace.
- [L¹ ∩ L² agreement for the Fourier transform in arbitrary dimension](../../../function-spaces/fourier-sobolev-spaces/l1-cap-l2-agreement-in-arbitrary-dimension.md): for $m\in L^1\cap L^2$, $\mathcal Fm(\xi)=(2\pi)^{-1/2}\int e^{-i\xi s}m(s)\,ds$ almost everywhere; so $\check m(s)=(\mathcal Fm)(-s)=(2\pi)^{-1/2}\int_{-k}^ke^{i\xi s}\,d\xi$ for almost every $s$, and $(2\pi)^{-1/2}\check m=K_E$ almost everywhere.
- [Plancherel inner-product identity](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): $\check m\in L^2$ with the norm of $m$, so $K_E\in L^2$.
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): $K_E$ is continuous. The interval integral over $[-k,k]$ equals the integral over the open band $(-k,k)$, as the endpoints are Lebesgue-null (Mathlib, `intervalIntegral.integral_of_le`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`), and this is the integral over $\mathbb R$ of the zero-extended integrand $\xi\mapsto\mathbf 1_{(-k,k)}(\xi)e^{i\xi s}$ (Mathlib, `MeasureTheory.integral_indicator`). This integrand is continuous in $s$ for each $\xi$, and its modulus is at most $\mathbf 1_{(-k,k)}(\xi)$, which is integrable as the band has finite measure (Mathlib, `MeasureTheory.integrableOn_const`, `measure_Ioo_lt_top`).
- [Invariance of the Bochner integral under $x \mapsto g - x$](../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-sub-left-eq-self.md): for each fixed $x$, $y\mapsto x-y$ preserves Lebesgue measure (Mathlib, `MeasureTheory.Measure.measurePreserving_sub_left`), so $y\mapsto K_E(x-y)$ lies in $L^2$ with the norm of $K_E$, and it agrees almost everywhere with $y\mapsto(2\pi)^{-1/2}\check m(x-y)$.
- [Bochner integral under almost everywhere equality](../../../harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-unchanged-by-null-modification.md): hence the integrals of $K_E(x-y)f(y)$ and of $(2\pi)^{-1/2}\check m(x-y)f(y)$ agree at every $x$ (Mathlib, `MeasureTheory.integral_congr_ae`), so $x\mapsto\int K_E(x-y)f(y)\,dy$ is the continuous representative of $P_Ef$.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): at $p=q=2$, $\int|K_E(x-y)|\,|f(y)|\,dy\le\|K_E\|_2\|f\|_2<\infty$ for every $x$, so each translated pairing is absolutely integrable; with $K_E(x-\cdot)$ and $f$ both in $L^2$, the product $K_E(x-\cdot)f$ is Bochner integrable (Mathlib, `MeasureTheory.MemLp.integrable_mul`, at $p=q=2$).

## Expansion

- Formalize the statement, derived here.

## Sources

The integral representation is derived here. For the operator and cutoff conventions:

- [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., AMS, Graduate Studies in Mathematics 157, 2014, §7.3, (7.31)–(7.32), p. 198; §7.5, (7.63), p. 204)][teschl2014mathematical] (not read; unverified).

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=216
