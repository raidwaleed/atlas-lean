# Hardy-type inequality for the Chebyshev weight and absolutely continuous functions

Let $\omega(x) = (1 - x^2)^{-1/2}$ for $-1 < x < 1$ be the Chebyshev weight. Let $u : [-1, 1] \to \mathbb{R}$ be [absolutely continuous](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md) with $u(-1) = u(1) = 0$, let $u'$ be its derivative, which exists at almost every point of $(-1, 1)$, and suppose that

$$
\int_{-1}^{1} u'(x)^2 \, \omega(x) \, dx < \infty .
$$

Then $u^2 (1 + x^2) \, \omega^5$ is integrable on $(-1, 1)$ and

$$
\int_{-1}^{1} u(x)^2 \, (1 + x^2) \, \omega(x)^5 \, dx \le \int_{-1}^{1} u'(x)^2 \, \omega(x) \, dx .
$$

See [Hardy-type inequality for the Chebyshev weight](chebyshev-weight-hardy-inequality.md) for the inequality on a weighted Sobolev space.

## Sources

- J. Shen and T. Tang, [*Spectral and High-Order Methods with Applications*](https://www.math.purdue.edu/~shen7/sp_intro12/book.pdf), Science Press, Beijing, 2006, Section 3.7, Lemma 3.7.1, (3.7.10)–(3.7.11), p. 134, for functions of a weighted Sobolev space.
