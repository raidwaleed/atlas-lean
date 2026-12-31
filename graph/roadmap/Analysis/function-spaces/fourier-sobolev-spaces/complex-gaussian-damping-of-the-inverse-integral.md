# Complex Gaussian damping of the inverse Fourier integral

Let $n\ge 1$ be an integer and let $f:\mathbb R^n\to\mathbb C$ be Lebesgue integrable. Use the Euclidean inner product and norm, and write $i$ for the imaginary unit. For $\xi\in\mathbb R^n$ put

$$
\widehat f(\xi)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-iy\cdot\xi}f(y)\,dy.
$$

For every $z\in\mathbb C$ with $\operatorname{Re}z>0$ and every $x\in\mathbb R^n$, both integrals below converge absolutely and

$$
(2\pi)^{-n/2}\int_{\mathbb R^n} e^{ix\cdot\xi-z|\xi|^2/2}\widehat f(\xi)\,d\xi
= (2\pi z)^{-n/2}\int_{\mathbb R^n}e^{-|x-y|^2/(2z)}f(y)\,dy.
$$

All integrals use Lebesgue measure. The power of $2\pi z$ uses the principal logarithm. No integrability assumption on $\widehat f$ is needed.

## Depends on

- [Real $n$-space with the Euclidean norm](../radial-sobolev-embedding/rn.md)
- [Euclidean volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The character-weighted Fourier integral](../../harmonic-analysis/fourier-transform/fourier-integral-for-a-bilinear-pairing/the-character-weighted-fourier-integral.md)
- [A single-valued power for complex arguments](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/a-single-valued-power-for-complex-arguments.md)

## Proof depends on

- [Modulus of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md), for $|e^{ix\cdot\xi-z|\xi|^2/2}e^{-iy\cdot\xi}|=e^{-\operatorname{Re}z\,|\xi|^2/2}$ and $|e^{-|x-y|^2/(2z)}|=e^{-\operatorname{Re}(1/z)|x-y|^2/2}\le1$, as $\operatorname{Re}(1/z)=\operatorname{Re}z/|z|^2>0$.
- [Gaussian integral](../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md), for the integrability of $e^{-\operatorname{Re}z\,|\xi|^2/2}$ on $\mathbb R^n$, a product of one-dimensional Gaussians.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for the integrability of $(\xi,y)\mapsto e^{-\operatorname{Re}z\,|\xi|^2/2}|f(y)|$ on $\mathbb R^n\times\mathbb R^n$.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for exchanging the integrals in $\xi$ and $y$.
- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md), with $b=z/2$ and $w=-(x-y)/(2\pi)$, for $\int e^{i(x-y)\cdot\xi-z|\xi|^2/2}\,d\xi=(2\pi/z)^{n/2}e^{-|x-y|^2/(2z)}$.
- [Principal power of a product when the arguments add without wrapping](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/principal-power-of-a-product-without-argument-wrap.md), for $(2\pi\cdot z^{-1})^{n/2}=(2\pi)^{n/2}(z^{-1})^{n/2}$ and $(2\pi\cdot z)^{n/2}=(2\pi)^{n/2}z^{n/2}$, as $\arg(2\pi)=0$ and $|\arg z|<\pi/2$.
- For $\operatorname{Re}z>0$, $|\arg z|<\pi/2$, hence $\arg z\ne\pi$ and $\arg z^{-1}=-\arg z$, so $(z^{-1})^{n/2}=(z^{n/2})^{-1}$; also $z^{-n/2}=(z^{n/2})^{-1}$, and for the positive real $2\pi$ the principal power agrees with the real power, $(2\pi)^{n/2}(2\pi)^{n/2}=(2\pi)^n$ (plain text; Mathlib, `Complex.abs_arg_lt_pi_div_two_iff`, `Complex.arg_inv`, `Complex.inv_cpow`, `Complex.cpow_neg`, `Complex.ofReal_cpow`).
- The complex Gaussian $\xi\mapsto e^{-b|\xi|^2+c\langle w,\xi\rangle}$ with $\operatorname{Re}b>0$ is integrable on the finite-dimensional space $\mathbb R^n$, so its modulus $e^{-\operatorname{Re}z|\xi|^2/2}$ (case $b=z/2$, $c=0$) is integrable; the product $(\xi,y)\mapsto e^{-\operatorname{Re}z|\xi|^2/2}|f(y)|$ is integrable on $\mathbb R^n\times\mathbb R^n$, and the integrand $e^{ix\cdot\xi-z|\xi|^2/2}e^{-iy\cdot\xi}f(y)$, which it majorizes in modulus, is integrable too; so is its partial integral in $y$, and a bounded measurable function times an integrable one is integrable (plain text; Mathlib, `GaussianFourier.integrable_cexp_neg_mul_sq_norm_add`, `MeasureTheory.Integrable.mul_prod`, `MeasureTheory.Integrable.mono`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.bdd_mul`).

## Sources

- The identity and absolute convergence are derived here.
- For the Gaussian and Fourier conventions only: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, 2014, §7.1, Lemma 7.3, (7.8), p. 188 (not read; unverified).
