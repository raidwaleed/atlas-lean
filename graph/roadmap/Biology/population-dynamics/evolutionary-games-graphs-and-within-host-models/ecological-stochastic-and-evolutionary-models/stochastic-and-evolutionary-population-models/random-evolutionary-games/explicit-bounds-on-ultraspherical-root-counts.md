# Explicit bounds on ultraspherical root counts

This page gives explicit bounds, valid for each finite degree, on the expected number of real roots of a random polynomial. Its Gaussian coefficients are weighted by binomial coefficients with one real shift $\alpha$. The game case $\alpha = 0$ counts the equilibria of random multiplayer two-strategy games.

**Setting.** In an infinite population playing a symmetric $(n+1)$-player game with two strategies $A$ and $B$, let $\xi_i = a_i - b_i$ be the gain sequence, where $a_i$ ($b_i$) is the payoff to an $A$- ($B$-) player whose $n$ co-players include $i$ $A$-players. The internal equilibria of the replicator dynamics are the positive roots of $P_n(x) = \sum_{i=0}^n \xi_i\binom{n}{i}x^i$ (with $x = y/(1-y)$, $y$ the frequency of $A$). For $\alpha > -1$ consider

$$P_n^{(\alpha,\alpha)}(x) = \sum_{i=0}^n \binom{n+\alpha}{n-i}^{1/2}\binom{n+\alpha}{i}^{1/2}\xi_i x^i,$$

with $\xi_0,\dots,\xi_n$ i.i.d. standard normal. Let $N_n^{(\alpha,\alpha)}$ be the number of real roots of $P_n^{(\alpha,\alpha)}$ and $\mathbb E N_n^{(\alpha,\alpha)}$ its expectation. The game polynomial is $\alpha = 0$.

**Theorem.** For every $n \ge 2$ and $\alpha > -1$,

$$\frac{2}{\pi}\sqrt{\frac{n(n+2\alpha)}{2n+2\alpha-1}} \le \mathbb E N_n^{(\alpha,\alpha)} \le \frac{2\sqrt n}{\pi}\left(1 + \ln 2 + \frac12\ln\frac{n+\alpha}{1+\alpha}\right).$$

For $n = 1$, $P_1^{(\alpha,\alpha)}$ is almost surely a nonconstant linear polynomial, so $\mathbb E N_1^{(\alpha,\alpha)} = 1$.

## Expansion

By the Kac–Rice formula, $\mathbb E N_n = \frac{1}{\pi}\int_{\mathbb R}\frac{\sqrt{A_n M_n - B_n^2}}{M_n}\,dx$. Here $M_n(x) = \sum_i c_i^2 x^{2i}$ is the variance of $P_n(x)$, and $A_n, B_n$ are the corresponding second moments involving the derivative. The finite-$n$ bounds for $P_n^{(\alpha,\alpha)}$ come from expressing the variance $M_n$ through the Jacobi polynomial $J_n^{(\alpha,\alpha)}(x) = \sum_{i=0}^n \binom{n+\alpha}{n-i}\binom{n+\alpha}{i}\big(\frac{x-1}{2}\big)^i\big(\frac{x+1}{2}\big)^{n-i}$, as $M_n(x) = (1-x^2)^n J_n^{(\alpha,\alpha)}\big(\frac{1+x^2}{1-x^2}\big)$. The symmetric zeros $\pm s_k$ of $J_n^{(\alpha,\alpha)}$ then give $M_n(x) = m_n\prod_k (x^2 + r_k)$ with $r_k = (1-s_k)/(1+s_k)$ and $r_k r_{n+1-k} = 1$.

## Sources

- V. H. Can, M. H. Duong and V. H. Pham, "On the expected number of real roots of random polynomials arising from evolutionary game theory", Communications in Mathematical Sciences 20 (2022), 1613–1636, <https://doi.org/10.4310/cms.2022.v20.n6.a7>; numbering as in arXiv:2010.14198: Theorem 3.3, Eq. (3.8) (part of Theorem 1.1).
