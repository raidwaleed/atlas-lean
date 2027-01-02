# Positive definite range and sharp logarithmic histogram recovery

For a probability law $\mu$ on $[0,1]$, vary the measurable boundary profile on the unit circle over all profiles with that law under probability arclength. At each $0 < r < 1$ record the largest and smallest Poisson integrals at the real point $r$ in the disc. Place them at $h$ and $-h$, respectively, where $h=\log((1+r)/(1-r))$. At zero place the mean of $\mu$. Call the resulting function the joined curve.

A real function $E$ on $\mathbb R$ is a joined curve if and only if it satisfies the following conditions:

1. It is locally absolutely continuous, $E'\in L^1(\mathbb R)$, and the limits $a=E(-\infty)$ and $b=E(+\infty)$ exist with $0\le a\le b\le 1$.
2. With $\widehat u(\xi)=\int_{\mathbb R} e^{-i\xi x}u(x)\,dx$, the function $G(\xi)=\cosh(\pi\xi/2)\widehat{E'}(\xi)$ is positive definite and $G(0)=b-a$.

The law $\mu$ is unique. For $t$ uniform on $(0,1)$ let $d(t)=\mu((t,1])$ and $X(t)=-\log\tan(\pi d(t)/2)$, using $-\infty$ at $d=1$ and $+\infty$ at $d=0$. The restriction $\lambda$ of the law of $X$ to $\mathbb R$ satisfies

$$
G(\xi)=\int_{\mathbb R}e^{-i\xi x}\,d\lambda(x).
$$

The remaining masses at $-\infty,+\infty$ are $a,1-b$. The range test includes atoms and the constant case $a=b$.

For the stability estimate, observe the derivative of the joined curve on the entire signed line. Fix $s,M>0$ and restrict to records with $d\lambda=f\,dx$ and

$$
\|f\|_{H^s}^2=\frac{1}{2\pi}\int_{\mathbb R}(1+\xi^2)^s|\widehat f(\xi)|^2\,d\xi\le M^2.
$$

Write $\|\cdot\|_2$ for the Lebesgue $L^2(\mathbb R)$ norm. For each $\delta>0$ there is a map $\mathcal R_{\delta,M}:L^2(\mathbb R)\to L^2(\mathbb R)$ such that, for sufficiently small $\delta/M$, every such record and every $g$ with $\|g-E'\|_2\le\delta$ satisfy

$$
\|\mathcal R_{\delta,M}(g)-f\|_2\le C_s M[\log(M/\delta)]^{-s},
$$

where $C_s$ depends only on $s$. Conversely there is $c=c(s,M)>0$ such that for all sufficiently small $\delta>0$ and every map $\mathcal R:L^2(\mathbb R)\to L^2(\mathbb R)$,

$$
\sup_{E,f,g}\|\mathcal R(g)-f\|_2\ge c[\log(1/\delta)]^{-s}.
$$

The supremum uses the same record and noise constraints. The lower bound still holds with $f$ smooth and strictly positive and with the masses at $-\infty$ and $+\infty$ both fixed at zero. The rate concerns the transformed threshold density, not the angular profile or continuation from a short interval of maximum readings.

## Depends on

- [Poisson Integral](../poisson-integral-formula-on-a-disc/poisson-integral.md) and [Fourier transform in angular frequency](../../harmonic-analysis/wavelets/wavelet-scattering-transform/angular-fourier.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md) and [Positive definite functions](../../../Probability/characteristic-functions/bochner-s-theorem/is-positive-definite.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) and [The Fourier Sobolev space $H^s(\mathbb R^n)$](../../function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md) with $n=1$ and the normalization above.

## Proof depends on

- [The signed extremal Poisson curve of a boundary histogram](the-signed-extremal-poisson-curve-of-a-boundary-histogram.md) for the convolution and uniqueness.
- [Bochner's theorem](../../../Probability/characteristic-functions/bochner-s-theorem/bochner.md) and [Fourier transforms determine finite signed measures](../../../MeasureTheory/measures/signed-measure-fourier-uniqueness/eq-of-integral-exp-eq.md) for the restriction of the threshold law to $\mathbb R$.
- [Inverse transform sampling](../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md) and [Exists Unique cdf iff](../../../Probability/distributions/distribution-functions/characterization-of-distribution-functions/exists-unique-cdf-iff.md) for reconstructing the boundary law.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md) on compact intervals.
- [Convolution theorem](../../harmonic-analysis/fourier-transform/convolution-theorem.md), [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md) and [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md) for the cutoff estimate.
- [Unitary angular-frequency Fourier transform of a Gaussian with complex coefficient](../../harmonic-analysis/fourier-transform/heisenberg-uncertainty-principle/fourier-transform-of-a-gaussian-with-complex-coefficient-in-angular-frequency.md) for a positive pair of densities with equal mass.

## Expansion

Separate the zero-mass case from the probability normalization in the range test. For noisy data compare the amplification of low frequencies with the Sobolev tail. For the lower bound keep the two densities positive, preserve both endpoint masses and compare their differentiated curves at one common noisy observation.

## Sources

The range and recovery results are derived here. For the disc Poisson representation and kernel: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021, §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229 (not read; unverified).
