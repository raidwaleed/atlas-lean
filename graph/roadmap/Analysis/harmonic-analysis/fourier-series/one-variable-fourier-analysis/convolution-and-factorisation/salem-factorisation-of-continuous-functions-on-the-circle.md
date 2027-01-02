# Salem's theorem: a continuous function on the circle is the convolution of an integrable function and a continuous function

Let $T > 0$ and let $m$ be the [Haar measure of total mass $1$](../../fourier-basis-of-the-circle/normalized-haar.md) on the circle $\mathbb{R}/T\mathbb{Z}$. For every continuous function $f : \mathbb{R}/T\mathbb{Z} \to \mathbb{C}$ there are an $m$-integrable function $k : \mathbb{R}/T\mathbb{Z} \to \mathbb{C}$ and a continuous function $g : \mathbb{R}/T\mathbb{Z} \to \mathbb{C}$ such that

$$f(x) = \int_{\mathbb{R}/T\mathbb{Z}} k(t)\,g(x - t)\,dm(t) \qquad \text{for every } x \in \mathbb{R}/T\mathbb{Z}.$$

## Expansion

Write $\sigma_N f = K_N * f$ for the Cesàro–Fourier means of $f$, where $K_N$ is the Fejér kernel, and $\|\cdot\|_\infty$ for the supremum norm. By Fejér's theorem there are integers $M_j \ge 2^j$ with $\|f - \sigma_{M_j - 1} f\|_\infty \le 2^{-j}$ for $j \ge 1$. The function

$$g = f + \sum_{j \ge 1} \big(f - \sigma_{M_j - 1} f\big)$$

is continuous, because the series converges uniformly, and its Fourier coefficients are $\widehat g(n) = b_{|n|}\,\widehat f(n)$ with

$$b_n = 1 + \sum_{j \ge 1} \min\Big(\frac{n}{M_j},\,1\Big) \qquad (n \ge 0).$$

The sequence $b_n$ is concave, nondecreasing and unbounded, and $b_0 = 1$. Hence $a_n = 1/b_n$ is convex and decreases to $0$, and $a_0 = 1$. The numbers $c_i = i\,(a_{i-1} - 2a_i + a_{i+1})$, for $i \ge 1$, are nonnegative. The differences $a_n - a_{n+1}$ are nonnegative and nonincreasing and have a finite sum, so $n\,(a_n - a_{n+1}) \to 0$, and a summation by parts and a telescoping sum give

$$\sum_{i > n} (i - n)\,(a_{i-1} - 2a_i + a_{i+1}) = a_n \qquad (n \ge 0).$$

For $n = 0$ this says that $\sum_i c_i = 1$. Since $K_{i-1}$ has $L^1$ norm $1$ and Fourier coefficients $\max(1 - |n|/i,\,0)$, the series $k = \sum_{i \ge 1} c_i K_{i-1}$ converges in $L^1$, and $\widehat k(n) = a_{|n|}$. The continuous functions $k * g$ and $f$ have the same Fourier coefficients $a_{|n|}\,b_{|n|}\,\widehat f(n) = \widehat f(n)$, so they are equal. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Edwards's book for the theorem on factorisation of continuous functions, compare the statement with it and give the place.

## Depends on

- [Normalized Haar measure on the additive circle](../../fourier-basis-of-the-circle/normalized-haar.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Fourier coefficient on the additive circle](../../fourier-basis-of-the-circle/coefficient.md)
- [The Fejér kernel](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-kernel.md)
- [Cesàro–Fourier means are convolutions with the Fejér kernel](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/cesaro-mean-eq-fejer-convolution.md)
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)
- [The Fejér kernel has $L^1$ norm one](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-norm-fejer-kernel.md)
- [Orthonormality of the circle characters](../../fourier-basis-of-the-circle/orthonormal.md): it gives the Fourier coefficients of $K_N$.
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): for $p = 1$, the series for $k$ has a sum.
- [A Fourier coefficient is bounded by the L¹ norm](../../fourier-coefficients/riemann-lebesgue-lemma/norm-fourier-coeff-le-integral-norm.md): the coefficients of $g$ and $k$ are found term by term.
- [The Fourier coefficient of a convolution](../../fourier-coefficients/convolution-coefficients/fourier-coeff-convolution.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md): $g$ is uniformly continuous, so $k * g$ is continuous.
- [Fourier coefficients determine a continuous function](../../fourier-coefficients/uniqueness-of-fourier-coefficients/eq-of-fourier-coeff-eq.md)

## Sources

- R. E. Edwards, *Fourier Series: A Modern Introduction*, Volume 1, 2nd ed., Graduate Texts in Mathematics 64, Springer, 1979 (not read; unverified).
