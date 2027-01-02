# Characteristic functions of nondegenerate stable laws

Let $0 < \alpha \le 2$. For real numbers $\sigma > 0$, $\beta \in [-1, 1]$ and $m$ let $\varphi_{\sigma,\beta,m} : \mathbb{R} \to \mathbb{C}$ be the function with $\varphi_{\sigma,\beta,m}(0) = 1$ and, for real $t \ne 0$,

$$
\varphi_{\sigma,\beta,m}(t) =
\begin{cases}
\exp\Bigl( -\sigma^\alpha |t|^\alpha \bigl( 1 - i \beta \operatorname{sgn}(t) \tan\tfrac{\pi\alpha}{2} \bigr) + i m t \Bigr) & \text{if } \alpha \ne 1, \\
\exp\Bigl( -\sigma |t| \bigl( 1 + i \beta \tfrac{2}{\pi} \operatorname{sgn}(t) \log |t| \bigr) + i m t \Bigr) & \text{if } \alpha = 1,
\end{cases}
$$

where $\operatorname{sgn}(t) = t / |t|$.

1. For all real $\sigma > 0$, $\beta \in [-1, 1]$ and $m$ there is exactly one Borel probability measure on $\mathbb{R}$ with [characteristic function](../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md) $\varphi_{\sigma,\beta,m}$. This measure is [stable of index $\alpha$](../stable-distributions-and-domains-of-attraction/is-stable.md) and [nondegenerate](../stable-distributions-and-domains-of-attraction/is-nondegenerate.md).
2. Every nondegenerate Borel probability measure on $\mathbb{R}$ that is stable of index $\alpha$ has the characteristic function $\varphi_{\sigma,\beta,m}$ for some real $\sigma > 0$, $\beta \in [-1, 1]$ and $m$.

The numbers $\alpha$, $\sigma$, $\beta$ and $m$ are called the index, the scale, the skewness and the shift.

## Remarks

For $\alpha = 2$ the tangent is $0$, so $\varphi_{\sigma,\beta,m}(t) = \exp(-\sigma^2 t^2 + i m t)$ does not depend on $\beta$: it is the characteristic function of the normal law with mean $m$ and variance $2 \sigma^2$. This is not part of the statement.

See [Power-law tail asymptotics of stable laws](power-law-tails-of-stable-laws.md) for the tails of these laws for $0 < \alpha < 2$.

## Expansion

*The first part.* A finite measure on $\mathbb{R}$ is determined by its characteristic function. For $\alpha = 2$ the law is normal. Let $\alpha < 2$, let $c_+, c_- \ge 0$ be real numbers that are not both $0$, and let $\nu$ be the measure on $\mathbb{R}$ with density $c_+ x^{-1-\alpha}$ for $x > 0$ and $c_- |x|^{-1-\alpha}$ for $x < 0$. Then $\int_{\mathbb{R}} \min(1, x^2)\, \nu(dx) < \infty$. For $t > 0$ and a real number $\kappa$ that depends only on $\alpha$,

$$
\int_0^\infty \bigl( e^{itx} - 1 - itx\, \mathbf{1}_{\{x \le 1\}} \bigr) x^{-1-\alpha}\, dx =
\begin{cases}
\Gamma(-\alpha)\, t^\alpha e^{-i\pi\alpha/2} + i \kappa t & \text{if } \alpha \ne 1, \\
-\tfrac{\pi}{2} t - i t \log t + i \kappa t & \text{if } \alpha = 1.
\end{cases}
$$

For $\alpha \ne 1$ the number $\kappa$ is $1/(\alpha - 1)$, and what remains to compute is the integral over $x > 0$ of $(e^{itx} - 1)\, x^{-1-\alpha}$ if $\alpha < 1$ and of $(e^{itx} - 1 - itx)\, x^{-1-\alpha}$ if $\alpha > 1$: replace $-it$ by a complex number $z$ with positive real part, integrate by parts to get $\Gamma(-\alpha) z^\alpha$, and let $z \to -it$. For $\alpha = 1$ the real part is $-\int_0^\infty (1 - \cos tx)\, x^{-2}\, dx = -\pi t / 2$; in the imaginary part substitute $y = tx$. The same integral with $-t$ in place of $t$ is the complex conjugate, and it gives the part of $\nu$ on $(-\infty, 0)$. So, up to a real multiple of $it$, the integral in the [Lévy–Khintchin representation](../levy-khintchin.md) is the exponent of $\varphi_{\sigma,\beta,0}(t)$ with

$$
\sigma^\alpha = -(c_+ + c_-)\, \Gamma(-\alpha) \cos\tfrac{\pi\alpha}{2} \quad (\alpha \ne 1), \qquad \sigma = \tfrac{\pi}{2} (c_+ + c_-) \quad (\alpha = 1), \qquad \beta = \frac{c_+ - c_-}{c_+ + c_-} .
$$

Here $\Gamma(-\alpha) \cos(\pi\alpha/2) < 0$ for $\alpha \in (0, 1) \cup (1, 2)$, so every $\sigma > 0$ and every $\beta \in [-1, 1]$ occur, and the drift in the representation gives every $m$. The measure is nondegenerate, because $|\varphi_{\sigma,\beta,m}(t)| = \exp(-\sigma^\alpha |t|^\alpha) < 1$ for $t \ne 0$. It is stable of index $\alpha$, because for $n \ge 1$ and real $t$

$$
\varphi_{\sigma,\beta,m}(t)^n = \varphi_{\sigma,\beta,m}(n^{1/\alpha} t)\, e^{i b_n t}, \qquad b_n = m (n - n^{1/\alpha}) \ \text{ if } \alpha \ne 1, \qquad b_n = \tfrac{2}{\pi} \sigma \beta\, n \log n \ \text{ if } \alpha = 1 .
$$

*The second part.* Let $\mu$ be nondegenerate and stable of index $\alpha$. For each $n \ge 1$ there is a real $b_n$ such that the $n$-fold convolution power $\mu^{*n}$ is the image of $\mu$ under $x \mapsto n^{1/\alpha} x + b_n$. Hence $\mu$ is the $n$-fold convolution power of its own image under $x \mapsto n^{-1/\alpha} (x - b_n / n)$, so $\mu$ is infinitely divisible. Let $s^2$ be the variance of its Gaussian part and $\nu$ its Lévy measure. For the two descriptions of $\mu^{*n}$ compare the variances of the Gaussian parts and the Lévy measures, which are determined by the measure ([Uniqueness of the Lévy–Khintchin triple](../uniqueness-of-the-levy-khintchin-triple.md)):

$$
n s^2 = n^{2/\alpha} s^2, \qquad n\, \nu(B) = \nu(n^{-1/\alpha} B) \quad \text{for every Borel set } B \subseteq \mathbb{R} .
$$

For real $r > 0$ let $N(r) = \nu((r, \infty))$, which is finite. Then $N(q^{1/\alpha} r) = N(r) / q$ for every rational $q > 0$, and for every real $q > 0$ because $N$ is nonincreasing, so $N(r) = N(1)\, r^{-\alpha}$. The same holds for $\nu((-\infty, -r))$.

- If $\alpha < 2$, the first equation with $n = 2$ gives $s = 0$, and $\nu$ has the density above with some $c_+, c_- \ge 0$. They are not both $0$, because $\mu$ is not a point mass. The first part gives the characteristic function.
- If $\alpha = 2$, then $\nu = 0$, because $\int_{\{0 < |x| \le 1\}} x^2\, \nu(dx) < \infty$. So $\mu$ is normal with variance $s^2$, where $s^2 > 0$ because $\mu$ is not a point mass, and $\sigma^2 = s^2 / 2$.

This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Samorodnitsky and Taqqu's book for the characteristic function of a stable law, compare the statement with it, the case $\alpha = 1$ included, and give the place.

## Depends on

- [Characteristic function of a measure](../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Stable distribution of a given index](../stable-distributions-and-domains-of-attraction/is-stable.md)
- [Nondegenerate measure on the real line](../stable-distributions-and-domains-of-attraction/is-nondegenerate.md)

## Proof depends on

- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)
- [Uniqueness of the Lévy–Khintchin triple](../uniqueness-of-the-levy-khintchin-triple.md)

## Sources

- G. Samorodnitsky and M. S. Taqqu, Stable Non-Gaussian Random Processes: Stochastic Models with Infinite Variance, Chapman & Hall (1994), Chapter 1 (Stable Random Variables on the Real Line), <https://doi.org/10.1201/9780203738818> (not read; unverified).
