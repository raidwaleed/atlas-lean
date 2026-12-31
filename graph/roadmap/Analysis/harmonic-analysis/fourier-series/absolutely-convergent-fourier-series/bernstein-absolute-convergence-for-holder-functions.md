# Bernstein's theorem: a periodic Hölder function of order above one half has an absolutely convergent Fourier series

Let $\frac12 < \alpha \le 1$ and $M \ge 0$, and let $f : \mathbb{R} \to \mathbb{C}$ be a $2\pi$-periodic function with

$$|f(x) - f(y)| \le M\,|x - y|^{\alpha} \qquad \text{for all } x, y \in \mathbb{R}.$$

For $k \in \mathbb{Z}$ let $\widehat f(k) = \frac{1}{2\pi} \int_0^{2\pi} f(t)\,e^{-ikt}\,dt$. Then

$$\sum_{k \in \mathbb{Z}} |\widehat f(k)| < \infty.$$

Consequently the series $\sum_{k \in \mathbb{Z}} \widehat f(k)\,e^{ikx}$ converges absolutely to $f(x)$ for every $x \in \mathbb{R}$, and uniformly in $x$.

## Remarks

See [Fourier coefficients of a $C^1$ periodic function are absolutely summable](summable-fourier-coeff-on-of-has-deriv-a.md) for continuously differentiable functions.

## Expansion

The function $f$ is continuous. For $h > 0$ let $g_h(x) = f(x + h) - f(x - h)$. This function is continuous and $2\pi$-periodic, and $|g_h(x)| \le M\,(2h)^{\alpha}$ for every $x$. A translation of the variable of integration gives

$$\widehat{g_h}(k) = \big(e^{ikh} - e^{-ikh}\big)\,\widehat f(k) = 2i\,\sin(kh)\,\widehat f(k) \qquad (k \in \mathbb{Z}).$$

So Parseval's identity for $g_h$ gives

$$\sum_{k \in \mathbb{Z}} 4\,\sin^2(kh)\,|\widehat f(k)|^2 = \frac{1}{2\pi} \int_0^{2\pi} |g_h(x)|^2\,dx \le M^2\,(2h)^{2\alpha}.$$

For an integer $j \ge 0$ let $A_j$ be the set of the $2^{j+1}$ integers $k$ with $2^j \le |k| < 2^{j+1}$. Take $h = \pi/2^{j+2}$. For $k \in A_j$ the number $|k|\,h$ lies in $[\pi/4, \pi/2)$, so $\sin^2(kh) \ge \frac12$, and therefore

$$\sum_{k \in A_j} |\widehat f(k)|^2 \le \frac{M^2}{2} \Big(\frac{\pi}{2^{j+1}}\Big)^{2\alpha}.$$

By the Cauchy–Schwarz inequality for a sum of $2^{j+1}$ terms,

$$\sum_{k \in A_j} |\widehat f(k)| \le 2^{(j+1)/2} \cdot \frac{M}{\sqrt2} \Big(\frac{\pi}{2^{j+1}}\Big)^{\alpha} = \frac{M\,\pi^{\alpha}}{\sqrt2}\;2^{-(j+1)(\alpha - 1/2)}.$$

Since $\alpha > \frac12$, the right-hand sides form a convergent geometric series in $j \ge 0$. The sets $A_j$ and $\{0\}$ are pairwise disjoint and their union is $\mathbb{Z}$, so $\sum_{k \in \mathbb{Z}} |\widehat f(k)| < \infty$. Because $f$ is continuous, its Fourier series then converges uniformly to $f$. This proof is not part of the statement.

- Source-check: look in Katznelson's book for Bernstein's theorem on absolutely convergent Fourier series, compare the statement with it and give the place.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Circle Fourier coefficients over any period](../convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/circle-fourier-coefficients-over-any-period.md)
- [Translation of a Lebesgue interval integral](../convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/translation-of-a-lebesgue-interval-integral.md)
- [The integral over one period is independent of the starting point](../convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/integral-over-a-period.md)
- [Parseval's identity on the circle](../convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Cauchy–Schwarz for finite sums](../../../../Algebra/big-operators/cauchy-schwarz-for-finite-sums/statement.md)
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [Uniform convergence from summable Fourier coefficients](../convergence-of-fourier-series/uniform-sum-from-summable-fourier-coefficients.md)

## Sources

- Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press, 2004 (not read; unverified).
