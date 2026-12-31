# A continuous function on the circle has an absolutely convergent Fourier series exactly when it is the convolution of two square-integrable functions

Let $T > 0$ and let $m$ be the [Haar measure of total mass $1$](../../fourier-basis-of-the-circle/normalized-haar.md) on the circle $\mathbb{R}/T\mathbb{Z}$. The Fourier coefficients of an integrable function $u : \mathbb{R}/T\mathbb{Z} \to \mathbb{C}$ are

$$\widehat u(n) = \int_{\mathbb{R}/T\mathbb{Z}} e^{-2\pi i n x/T}\,u(x)\,dm(x) \qquad (n \in \mathbb{Z}).$$

For all square-integrable functions $g, h : \mathbb{R}/T\mathbb{Z} \to \mathbb{C}$ and every $x \in \mathbb{R}/T\mathbb{Z}$ the function $y \mapsto g(y)\,h(x - y)$ is integrable, and the convolution

$$(g * h)(x) = \int_{\mathbb{R}/T\mathbb{Z}} g(y)\,h(x - y)\,dm(y)$$

is a continuous function of $x$ with $\sum_{n \in \mathbb{Z}} |\widehat{g * h}(n)| < \infty$. Conversely, for every continuous function $f : \mathbb{R}/T\mathbb{Z} \to \mathbb{C}$ with $\sum_{n \in \mathbb{Z}} |\widehat f(n)| < \infty$ there are square-integrable functions $g$ and $h$ such that $f(x) = (g * h)(x)$ for every $x$.

So the [Wiener algebra on the circle](../../absolutely-convergent-fourier-series/in-wiener-algebra.md), the set of the continuous functions with absolutely convergent Fourier series, is the set of the convolutions of two square-integrable functions.

## Expansion

Write $e_n(x) = e^{2\pi i n x/T}$. For square-integrable $g$ and $h$ and every $x$, the function $y \mapsto g(y)\,h(x - y)$ is integrable by the Cauchy–Schwarz inequality, and the function $y \mapsto \overline{h(x - y)}$ has the Fourier coefficients $\overline{e_n(x)\,\widehat h(n)}$. So Parseval's identity for two functions gives

$$(g * h)(x) = \sum_{n \in \mathbb{Z}} \widehat g(n)\,\widehat h(n)\,e_n(x),$$

where $\sum_n |\widehat g(n)\,\widehat h(n)| \le \|g\|_2\,\|h\|_2$. The series converges uniformly in $x$, so $g * h$ is continuous, and its $n$-th Fourier coefficient is $\widehat g(n)\,\widehat h(n)$.

For the converse, let $f$ be continuous with $\sum_n |\widehat f(n)| < \infty$. Let $v_n = |\widehat f(n)|^{1/2}$, and let $w_n = \widehat f(n)/|\widehat f(n)|^{1/2}$ if $\widehat f(n) \ne 0$ and $w_n = 0$ otherwise. Both sequences are square-summable, so there are square-integrable $g$ and $h$ with $\widehat g(n) = v_n$ and $\widehat h(n) = w_n$ for all $n$. By the displayed identity $(g * h)(x)$ is $\sum_n \widehat f(n)\,e_n(x)$, which is $f(x)$ for every $x$ because $f$ is continuous and its coefficients are summable. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Edwards's book for the description of the functions with absolutely convergent Fourier series as convolutions of square-integrable functions, compare the statement with it and give the place.

## Depends on

- [Normalized Haar measure on the additive circle](../../fourier-basis-of-the-circle/normalized-haar.md)
- [Fourier coefficient on the additive circle](../../fourier-basis-of-the-circle/coefficient.md)
- [Wiener algebra on the circle](../../absolutely-convergent-fourier-series/in-wiener-algebra.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Invariance of the lower Lebesgue integral under $x \mapsto g - x$](../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/lintegral-sub-left-eq-self.md): $y \mapsto h(x - y)$ is square-integrable with the norm of $h$.
- [Fourier Hilbert basis on a circle](../../fourier-basis-of-the-circle/basis.md): every square-summable family is the family of Fourier coefficients of a square-integrable function.
- [Coordinates in the circle Fourier basis](../../fourier-basis-of-the-circle/coordinates.md)
- [Parseval’s identity for a Hilbert basis](../../../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md)
- [Parseval's identity on the circle](../../convergence-of-fourier-series/parseval-identity-on-the-circle.md): for the bound by $\|g\|_2\,\|h\|_2$.
- [Uniform convergence from summable Fourier coefficients](../../convergence-of-fourier-series/uniform-sum-from-summable-fourier-coefficients.md)

## Sources

- R. E. Edwards, *Fourier Series: A Modern Introduction*, Volume 1, 2nd ed., Graduate Texts in Mathematics 64, Springer, 1979 (not read; unverified).
