# Orthogonality of the Laguerre polynomials

Let $\alpha > -1$ be a real number. For every integer $n \ge 0$ the *Laguerre polynomial* $L_n^{(\alpha)}$ is the function of $x > 0$ given by the Rodrigues formula

$$
L_n^{(\alpha)}(x) = \frac{x^{-\alpha} e^{x}}{n!}\, \frac{d^n}{dx^n} \bigl( x^{n + \alpha} e^{-x} \bigr).
$$

By Leibniz's rule it is the polynomial

$$
L_n^{(\alpha)}(x) = \sum_{k=0}^{n} (-1)^k \binom{n + \alpha}{n - k} \frac{x^k}{k!}, \qquad \binom{s}{j} = \frac{s (s-1) \cdots (s - j + 1)}{j!},
$$

of degree $n$. Then for all integers $m, n \ge 0$

$$
\int_0^\infty L_m^{(\alpha)}(x)\, L_n^{(\alpha)}(x)\, x^{\alpha} e^{-x}\, dx =
\begin{cases}
\dfrac{\Gamma(n + \alpha + 1)}{n!} & \text{if } m = n, \\
0 & \text{if } m \ne n.
\end{cases}
$$

## Expansion

Let $0 \le m \le n$, and let $h(x) = x^{n + \alpha} e^{-x}$. For $0 \le j < n$ the $j$-th derivative of $h$ is $e^{-x} x^{n + \alpha - j}$ times a polynomial. Since $n + \alpha - j > 0$, it tends to $0$ as $x \to 0$ and as $x \to \infty$, also after multiplication by a polynomial. So one can integrate by parts $n$ times, and

$$
\int_0^\infty x^m L_n^{(\alpha)}(x)\, x^{\alpha} e^{-x}\, dx = \frac{1}{n!} \int_0^\infty x^m h^{(n)}(x)\, dx = \frac{(-1)^n}{n!} \int_0^\infty \Bigl( \frac{d^n}{dx^n} x^m \Bigr) h(x)\, dx .
$$

This is $0$ if $m < n$, and it is $(-1)^n \Gamma(n + \alpha + 1)$ if $m = n$. So $L_n^{(\alpha)}$ is orthogonal to all polynomials of degree less than $n$. For $m = n$ only the leading term of the first factor counts, and the leading coefficient of $L_n^{(\alpha)}$ is $(-1)^n / n!$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Szegő's book for the definition and the orthogonality of the Laguerre polynomials, compare the normalisation and the range of $\alpha$ with the statement and give the place.

## Depends on

- [Euler gamma function of a complex variable](../../Analysis/special-functions/gamma-function/euler-gamma-function/complex-gamma.md), for $\Gamma$

## Proof depends on

- [The interval integral of the product rule](../../Analysis/real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md), for the integration by parts on bounded intervals, before the limit

## Related topics

- [Classical orthogonal polynomial family](classical-orthogonal-polynomial-family.md)

## Sources

- G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society Colloquium Publications 23, 1975 (not read; unverified).
