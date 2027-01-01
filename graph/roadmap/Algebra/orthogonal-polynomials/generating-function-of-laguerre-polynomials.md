# Generating function of the Laguerre polynomials

Let $\alpha$ be a complex number. For every integer $n \ge 0$ and every $x \in \mathbb{C}$ let

$$
L_n^{(\alpha)}(x) = \sum_{k=0}^{n} (-1)^k \binom{n + \alpha}{n - k} \frac{x^k}{k!}, \qquad \binom{s}{j} = \frac{s (s-1) \cdots (s - j + 1)}{j!},
$$

be the *Laguerre polynomial*. Then for all $x, t \in \mathbb{C}$ with $|t| < 1$ the following series converges absolutely, and

$$
\sum_{n=0}^{\infty} L_n^{(\alpha)}(x)\, t^n = (1 - t)^{-\alpha - 1} \exp\Bigl( - \frac{x t}{1 - t} \Bigr).
$$

Here $(1 - t)^{s} = \exp(s \log(1 - t))$ with the principal logarithm.

## Expansion

For a fixed integer $k \ge 0$ one puts $n = k + j$ and uses the binomial series

$$
\sum_{j=0}^{\infty} \binom{k + j + \alpha}{j}\, t^j = (1 - t)^{-\alpha - k - 1}.
$$

So the terms with the factor $x^k$ have the sum $\frac{1}{k!} \bigl( \frac{-xt}{1 - t} \bigr)^k (1 - t)^{-\alpha - 1}$, and the sum over $k$ is an exponential series. The order of summation can be changed: with $a = |\alpha|$ the absolute value of $\binom{k+j+\alpha}{j}$ is at most $\binom{k+j+a}{j}$, so the double series of the absolute values is at most $(1 - |t|)^{-a-1} \exp(|xt|/(1 - |t|))$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Szegő's book for the generating function of the Laguerre polynomials, compare the statement with it, in particular the range of $\alpha$, and give the place.

## Depends on

- [Combining logarithmic magnitude and phase](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-complex-logarithm/combining-logarithmic-magnitude-and-phase.md), for the power of $1 - t$
- [A single-valued power for complex arguments](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/a-single-valued-power-for-complex-arguments.md), for the power of $1 - t$

## Proof depends on

- [Binomial series for $(1-z)^{-a}$](../../Analysis/sequences-and-series/power-series/binomial-series-for-one-minus-z-to-minus-a.md), for the sum over $j$, with the exponent $\alpha + k + 1$
- [Power series of the exponential function](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md), for the sum over $k$

## Related topics

- [Orthogonality of the Laguerre polynomials](orthogonality-of-laguerre-polynomials.md)

## Sources

- G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society Colloquium Publications 23, 1975 (not read; unverified).
