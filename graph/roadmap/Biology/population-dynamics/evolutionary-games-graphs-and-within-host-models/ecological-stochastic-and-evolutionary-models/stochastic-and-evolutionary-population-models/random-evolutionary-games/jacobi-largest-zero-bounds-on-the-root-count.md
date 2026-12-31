# Jacobi largest-zero bounds on the root count

This page bounds the expected number of real roots of a random polynomial for each finite degree. Its Gaussian coefficients are weighted by binomial coefficients with one real shift $\alpha$. The bounds are in terms of the largest zero of an associated ultraspherical Jacobi polynomial. The game case $\alpha = 0$ counts the equilibria of random multiplayer games.

**Setting.** In an infinite population playing a symmetric $(n+1)$-player game with two strategies $A$ and $B$, let $\xi_i = a_i - b_i$ be the gain sequence, where $a_i$ ($b_i$) is the payoff to an $A$- ($B$-) player whose $n$ co-players include $i$ $A$-players. The internal equilibria of the replicator dynamics are the positive roots of $P_n(x) = \sum_{i=0}^n \xi_i\binom{n}{i}x^i$ (with $x = y/(1-y)$, $y$ the frequency of $A$). For $\alpha > -1$ consider

$$P_n^{(\alpha,\alpha)}(x) = \sum_{i=0}^n \binom{n+\alpha}{n-i}^{1/2}\binom{n+\alpha}{i}^{1/2}\xi_i x^i,$$

with $\xi_0,\dots,\xi_n$ i.i.d. standard normal. Let $N_n^{(\alpha,\alpha)}$ be the number of real roots of $P_n^{(\alpha,\alpha)}$ and $\mathbb E N_n^{(\alpha,\alpha)}$ its expectation. Let $s_n \in (0,1)$ be the largest root of the degree-$n$ Jacobi polynomial

$$J_n^{(\alpha,\alpha)}(x) = \sum_{i=0}^n \binom{n+\alpha}{n-i}\binom{n+\alpha}{i}\Big(\frac{x-1}{2}\Big)^i\Big(\frac{x+1}{2}\Big)^{n-i}.$$

**Theorem.** For every $n \ge 2$ and $\alpha > -1$,

$$\sqrt n\,\frac{1 - s_{n}}{1 + s_{n}} \le \mathbb E N_n^{(\alpha,\alpha)} \le \sqrt n\,\frac{1+s_{n}}{1-s_{n}}.$$

For $\alpha = \beta$ the zeros of $J_n^{(\alpha,\alpha)}$ are symmetric about $0$, which the bound uses. Without this symmetry the largest zero need not be positive (for $n = 1$, $\alpha = 2$, $\beta = 0$ it is $-1/2$), and no bound of this form is claimed for $\alpha \ne \beta$.

## Expansion

By the Kac–Rice formula, $\mathbb E N_n = \frac{1}{\pi}\int_{\mathbb R}\frac{\sqrt{A_n M_n - B_n^2}}{M_n}\,dx$. Here $M_n(x) = \sum_i c_i^2 x^{2i}$ is the variance of $P_n(x)$, and $A_n, B_n$ are the corresponding second moments involving the derivative. The bounds come from expressing the variance $M_n$ through the Jacobi polynomial, $M_n(x) = (1-x^2)^n J_n^{(\alpha,\alpha)}\big(\frac{1+x^2}{1-x^2}\big)$. The symmetric zeros $\pm s_k$ of $J_n^{(\alpha,\alpha)}$ then give $M_n(x) = m_n\prod_k (x^2 + r_k)$ with $r_k = (1-s_k)/(1+s_k)$ and $r_k r_{n+1-k} = 1$. This bounds the Kac–Rice density between multiples of $1/(x^2 + r_1)$ and $1/(x^2 + r_n)$.

## Sources

- V. H. Can, M. H. Duong and V. H. Pham, "On the expected number of real roots of random polynomials arising from evolutionary game theory", Communications in Mathematical Sciences 20 (2022), 1613–1636, <https://doi.org/10.4310/cms.2022.v20.n6.a7>; numbering as in arXiv:2010.14198: Theorem 3.2, Eq. (3.3) (part of Theorem 1.1).
