# The signed extremal Poisson curve of a boundary histogram

Give the unit circle probability arclength $dm=d\theta/(2\pi)$, $-\pi\le\theta<\pi$. Fix a probability law $\mu$ on $[0,1]$. For each labeled radius $0 < r < 1$ take the maximum and minimum of

$$
\int_{-\pi}^{\pi} \frac{1-r^2}{1-2r\cos\theta+r^2}\,u(\theta)\,dm(\theta)
$$

over all measurable profiles $u$ with law $\mu$ under $m$, not just the rotations of a fixed profile. Let $Q$ be the increasing quantile of $\mu$ on $(0,1)$ and put $z=|\theta|/\pi$. Up to null sets, the decreasing rearrangement $Q(1-z)$ attains the maximum at every radius and the increasing rearrangement $Q(z)$ attains the minimum at every radius.

For $h=\log((1+r)/(1-r))$, let $E(h)$ be the maximum and $E(-h)$ the minimum. Set $E(0)=\int t\,d\mu(t)$. For a threshold $t$ uniform on $(0,1)$ put

$$
d(t)=\mu((t,1]),\qquad X(t)=-\log\tan\bigl(\pi d(t)/2\bigr),
$$

with $X=-\infty$ for $d=1$ and $X=+\infty$ for $d=0$. Let $\lambda$ be the restriction of the law of $X$ to $\mathbb R$. If $a,b$ are the essential minimum and maximum of the temperature, the masses of $X$ at $-\infty,+\infty$ are $a,1-b$, respectively. These need not be the masses of $\mu$ at $0,1$.

The joined curve $E$ is smooth. With $B(y)=(2/\pi)\arctan(e^y)$ and $k(y)=1/(\pi\cosh y)$, it satisfies

$$
E(y)=a+\int_{\mathbb R}B(y-x)\,d\lambda(x),\qquad
E'(y)=\int_{\mathbb R}k(y-x)\,d\lambda(x),
$$

$$
\lim_{y\to-\infty}E(y)=a,\qquad \lim_{y\to+\infty}E(y)=b.
$$

The kernel has Fourier transform $\int_{\mathbb R}e^{-i\xi y}k(y)\,dy=1/\cosh(\pi\xi/2)$. Exact maximum readings on any nonempty open interval of radii in $(0,1)$ determine $\mu$ uniquely, including for constant or atomic laws. They need not determine the original angular ordering.

## Depends on

- [Poisson Integral](../poisson-integral-formula-on-a-disc/poisson-integral.md)
- [Quantile function of a real measure](../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) for ordering values with the prescribed law.
- [Fourier transform in angular frequency](../../harmonic-analysis/wavelets/wavelet-scattering-transform/angular-fourier.md)

## Proof depends on

- [Inverse transform sampling](../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md) and [The quantile function as a generalized inverse of the cdf](../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md) for the nested arcs.
- [The integral from upper level sets](../../../MeasureTheory/integration/layer-cake-formula/integral-from-upper-level-sets.md) and [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md) for the endpoint limits and differentiation.
- [Morera's theorem for triangles](../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/morera-for-triangles.md) and [Identity theorem for agreement on a sequence](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md) for continuation of the derivative.
- [The residue theorem for a null-homologous cycle](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/the-residue-theorem-with-signed-winding-numbers-for-a-cycle.md) for the Fourier transform of $k$.
- [Fourier transforms determine finite signed measures](../../../MeasureTheory/measures/signed-measure-fourier-uniqueness/eq-of-integral-exp-eq.md) for uniqueness of $\lambda$.

## Related topics

- [Harmonic measure](is-harmonic-measure.md) for the weight assigned to a boundary arc by an interior observation.

## Expansion

Compare centered and antipodal arcs of each prescribed length, keeping all superlevel sets nested. Separate the two infinite atoms before differentiating. Recover the ordered threshold function from the quantile of its law, then recover the right-continuous survival function of the temperature.

## Sources

The extremal curve and its identification of the law are derived here. For the disc Poisson representation and kernel: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021, §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229 (not read; unverified).
