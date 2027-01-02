# Convergence of the Fourier partial sums at a point where the divided difference is integrable

Let $T>0$, let $G=\mathbb R/T\mathbb Z$ with its Haar probability measure, and write $e_n(y)=e^{2\pi iny/T}$ for $n\in\mathbb Z$. Let $f:G\to\mathbb C$ be integrable, and let $x\in G$. Suppose that the function

$$
y\longmapsto\frac{f(y)-f(x)}{e_1(y)-e_1(x)},
$$

with the value $0$ at $y=x$, is integrable on $G$. Then the [partial Fourier sums](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/partial-fourier-sum.md) of $f$ converge at $x$:

$$
\sum_{n=-N}^{N}\widehat f(n)\,e_n(x)\longrightarrow f(x)\qquad(N\to\infty),
$$

where $\widehat f(n)$ is the integral of $e_{-n}f$ over $G$.

## Remarks

For an integrable function $f$ the condition says that $\int_{-T/2}^{T/2}\frac{|f(x+t)-f(x)|}{|t|}\,dt<\infty$. For $0<|t|\le T/2$ one has $|e_1(x+t)-e_1(x)|=2|\sin(\pi t/T)|$, and this number lies between $4|t|/T$ and $2\pi|t|/T$. This is not part of the formal statement.

## Proof sketch

Let $u$ be the function in the hypothesis. Then $f=f(x)+(e_1-e_1(x))\,u$ on $G$. The $N$-th partial Fourier sum of a constant function is that constant. The $n$-th Fourier coefficient of $e_1u$ is $\widehat u(n-1)$, so the $N$-th partial Fourier sum of $(e_1-e_1(x))\,u$ at $x$ is

$$
\sum_{n=-N}^{N}\bigl(\widehat u(n-1)\,e_n(x)-\widehat u(n)\,e_{n+1}(x)\bigr)=\widehat u(-N-1)\,e_{-N}(x)-\widehat u(N)\,e_{N+1}(x).
$$

Both coefficients on the right tend to $0$ by the [Riemann–Lebesgue lemma](../../fourier-coefficients/riemann-lebesgue-lemma/tendsto-fourier-coeff-cofinite.md), since $u$ is integrable.

## Sources

- Jiří Lebl, *Basic Analysis II*, v6.3, §11.8, Theorem 11.8.10 and its proof, pp. 202–203, <https://www.jirka.org/ra/>, for period $2\pi$, Riemann integrable functions and a local Lipschitz bound at $x$.
