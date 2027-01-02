# Dini's test for convergence of a Fourier series at a point

Let $f : \mathbb{R} \to \mathbb{C}$ be $2\pi$-periodic and Lebesgue integrable on $[-\pi, \pi]$, and for each integer $N \ge 0$ let $S_N f$ be its $N$-th [symmetric Fourier partial sum](fourier-partial-sum.md),

$$S_N f(x) = \sum_{k=-N}^{N} \widehat f(k)\,e^{ikx}, \qquad \widehat f(k) = \frac{1}{2\pi} \int_0^{2\pi} f(t)\,e^{-ikt}\,dt.$$

Let $x \in \mathbb{R}$ and $s \in \mathbb{C}$ be such that

$$\int_0^{\pi} \frac{|f(x+t) + f(x-t) - 2s|}{t}\,dt < \infty.$$

Then $S_N f(x) \to s$ as $N \to \infty$.

## Remarks

The integral condition holds with $s = f(x)$ when there are $C \ge 0$, $\alpha > 0$ and $0 < \delta \le \pi$ with $|f(x+t) - f(x)| \le C\,|t|^{\alpha}$ for $|t| \le \delta$, because the integrand is then at most $2C\,t^{\alpha-1}$ on $(0, \delta]$ and is integrable on $[\delta, \pi]$. This is not part of the formal statement. See [Fourier convergence at a point of differentiability](regularity-and-divergence-of-fourier-sums/fourier-convergence-at-a-point-of-differentiability.md) for continuous functions that are differentiable at $x$.

## Expansion

Let $D_N(t) = \sum_{k=-N}^{N} e^{ikt}$ be the Dirichlet kernel. It is even and $2\pi$-periodic, and $\frac{1}{2\pi}\int_{-\pi}^{\pi} D_N(t)\,dt = 1$. Insert the formula for $\widehat f(k)$ into $S_N f(x)$ and substitute $x + t$ for the variable of integration. Since $f$ and $D_N$ are $2\pi$-periodic and $D_N$ is even,

$$S_N f(x) = \frac{1}{2\pi} \int_{-\pi}^{\pi} f(x+t)\,D_N(t)\,dt = \frac{1}{2\pi} \int_0^{\pi} \big(f(x+t) + f(x-t)\big)\,D_N(t)\,dt.$$

Since also $\frac{1}{2\pi} \int_0^{\pi} 2\,D_N(t)\,dt = 1$, the function $\varphi(t) = f(x+t) + f(x-t) - 2s$ satisfies

$$S_N f(x) - s = \frac{1}{2\pi} \int_0^{\pi} \varphi(t)\,D_N(t)\,dt.$$

For $0 < t \le \pi$ the sine quotient for $D_N$ and the addition formula for the sine give

$$D_N(t) = \frac{\sin((N + \frac12)\,t)}{\sin(t/2)} = \frac{\cos(t/2)}{\sin(t/2)}\,\sin(Nt) + \cos(Nt).$$

The function $\varphi$ is integrable on $(0, \pi)$. The function $\psi(t) = \varphi(t)\cos(t/2)/\sin(t/2)$ is measurable there, and $|\psi(t)| \le \pi\,|\varphi(t)|/t$, because $\sin(t/2) \ge t/\pi$ for $0 \le t \le \pi$ by the concavity of the sine on $[0, \pi/2]$. So $\psi$ is integrable on $(0, \pi)$ by hypothesis. Extend $\varphi$ and $\psi$ by $0$ to $[-\pi, \pi]$. The sine and the cosine are combinations of $e^{iNt}$ and $e^{-iNt}$, so by the Riemann–Lebesgue lemma on $[-\pi, \pi]$

$$S_N f(x) - s = \frac{1}{2\pi} \int_0^{\pi} \psi(t)\,\sin(Nt)\,dt + \frac{1}{2\pi} \int_0^{\pi} \varphi(t)\,\cos(Nt)\,dt \to 0 \qquad (N \to \infty).$$

This proof is not part of the statement.

- Source-check: look in Zygmund's book for Dini's test, compare the statement with it and give the place.

## Depends on

- [Symmetric Fourier partial sums](fourier-partial-sum.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Values of the Dirichlet kernel on the whole circle](dirichlet-kernel-on-the-whole-circle.md)
- [The Dirichlet kernel has integral one](../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-dirichlet-sum.md)
- [Circle Fourier coefficients over any period](regularity-and-divergence-of-fourier-sums/circle-fourier-coefficients-over-any-period.md): for the coefficient of index $0$ of $D_N$, it turns the integral over the circle into $\frac{1}{2\pi}\int_{-\pi}^{\pi}$.
- [Translation of a Lebesgue interval integral](regularity-and-divergence-of-fourier-sums/translation-of-a-lebesgue-interval-integral.md)
- [The integral over one period is independent of the starting point](regularity-and-divergence-of-fourier-sums/integral-over-a-period.md)
- [Riemann–Lebesgue lemma on an interval](../fourier-coefficients/riemann-lebesgue-lemma/tendsto-fourier-coeff-on-cofinite.md)

## Sources

- A. Zygmund, *Trigonometric Series*, 2nd ed., Volume I, Cambridge University Press, 1959 (not read; unverified).
