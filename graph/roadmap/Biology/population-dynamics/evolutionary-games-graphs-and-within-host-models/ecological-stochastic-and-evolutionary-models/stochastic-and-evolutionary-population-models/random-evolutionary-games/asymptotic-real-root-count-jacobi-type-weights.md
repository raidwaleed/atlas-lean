# Asymptotic real-root count, Jacobi-type weights

This page is about random polynomials with Gaussian coefficients weighted by square roots of products of two binomial coefficients with real shifts $\alpha, \beta$. The family generalizes the polynomial behind random multiplayer two-strategy games. The question is how the expected number of real roots grows with the degree.

**Setting.** In an infinite population playing a symmetric $(n+1)$-player game with two strategies $A$ and $B$, let $\xi_i = a_i - b_i$ be the gain sequence, where $a_i$ ($b_i$) is the payoff to an $A$- ($B$-) player whose $n$ co-players include $i$ $A$-players. The internal equilibria of the replicator dynamics are the positive roots of $P_n(x) = \sum_{i=0}^n \xi_i\binom{n}{i}x^i$, where $x = y/(1-y)$ and $y$ is the frequency of $A$. For $\alpha,\beta > -1$ consider

$$P_n^{(\alpha,\beta)}(x) = \sum_{i=0}^n \binom{n+\alpha}{n-i}^{1/2}\binom{n+\beta}{i}^{1/2}\xi_i x^i,$$

with $\xi_0,\dots,\xi_n$ i.i.d. standard normal. Let $N_n^{(\alpha,\beta)}$ be the number of real roots of $P_n^{(\alpha,\beta)}$ and $\mathbb E N_n^{(\alpha,\beta)}$ its expectation. The game polynomial is $\alpha = \beta = 0$.

For $n = 1$, $P_1^{(\alpha,\beta)}$ is almost surely a nonconstant linear polynomial, so $\mathbb E N_1^{(\alpha,\beta)} = 1$.

**Theorem.** For every $\alpha,\beta > -1$, as $n \to \infty$,

$$\mathbb E N_n^{(\alpha,\beta)} \sim \sqrt{2n}.$$

## Expansion

By the Kac–Rice formula, $\mathbb E N_n = \frac{1}{\pi}\int_{\mathbb R}\frac{\sqrt{A_n M_n - B_n^2}}{M_n}\,dx$. Here $M_n(x) = \sum_i c_i^2 x^{2i}$ is the variance of $P_n(x)$, and $A_n, B_n$ are the corresponding second moments involving the derivative.

## Sources

- V. H. Can, M. H. Duong and V. H. Pham, "On the expected number of real roots of random polynomials arising from evolutionary game theory", Communications in Mathematical Sciences 20 (2022), 1613–1636, <https://doi.org/10.4310/cms.2022.v20.n6.a7>; numbering as in arXiv:2010.14198: Theorem 1.2, second part of Eq. (1.9).
