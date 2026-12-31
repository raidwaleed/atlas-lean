# Hardy-type inequality for the Chebyshev weight

Let $I = (-1, 1)$ and let $\omega(x) = (1 - x^2)^{-1/2}$ be the Chebyshev weight. Let $L^2_\omega(I)$ be the space of measurable $u : I \to \mathbb{R}$ with $\int_{-1}^{1} u^2 \omega \, dx < \infty$, let $H^1_\omega(I)$ be the space of $u \in L^2_\omega(I)$ whose weak derivative $u'$ also lies in $L^2_\omega(I)$, and let $H^1_{0,\omega}(I) = \{u \in H^1_\omega(I) : u(\pm 1) = 0\}$. Here $u(\pm 1)$ are the endpoint values of the representative of $u$ that is absolutely continuous on $[-1, 1]$; it exists because $\omega \ge 1$, so that $u'$ is integrable on $I$. Then every $u \in H^1_{0,\omega}(I)$ satisfies

$$
\int_{-1}^{1} u(x)^2 \, (1 + x^2) \, \omega(x)^5 \, dx \le \int_{-1}^{1} u'(x)^2 \, \omega(x) \, dx .
$$

See [Hardy-type inequality for the Chebyshev weight and absolutely continuous functions](chebyshev-weight-hardy-inequality-for-absolutely-continuous-functions.md) for the inequality stated for absolutely continuous functions.

## Depends on

- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Hardy-type inequality for the Chebyshev weight and absolutely continuous functions](chebyshev-weight-hardy-inequality-for-absolutely-continuous-functions.md), applied to the absolutely continuous representative.
- [Nikodym’s characterization by absolute continuity on coordinate lines](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/nikodym-characterization-on-coordinate-lines.md), in dimension one: a representative that is absolutely continuous on the compact subintervals of $I$, with the weak derivative as its derivative almost everywhere; the continuous representatives on two such subintervals agree where both are defined. Since $u'$ is integrable on $I$, the representative extends to an absolutely continuous function on $[-1, 1]$.

## Sources

- J. Shen and T. Tang, [*Spectral and High-Order Methods with Applications*](https://www.math.purdue.edu/~shen7/sp_intro12/book.pdf), Science Press, Beijing, 2006, Section 1.8, (1.8.1), p. 61 (the weighted spaces), and Section 3.7, Lemma 3.7.1, (3.7.10)–(3.7.11), p. 134.
