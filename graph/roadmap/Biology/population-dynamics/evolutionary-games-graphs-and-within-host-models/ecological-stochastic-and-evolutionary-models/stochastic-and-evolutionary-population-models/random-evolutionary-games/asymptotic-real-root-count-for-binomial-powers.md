# Asymptotic real-root count for binomial powers

This page is about random polynomials whose Gaussian coefficients are weighted by powers of binomial coefficients. The family includes the polynomial whose positive roots are the internal equilibria of random multiplayer two-strategy games. The question is how many real roots such a polynomial has on average when its degree is large.

**Setting.** In an infinite population playing a symmetric $(n+1)$-player game with two strategies $A$ and $B$, let $a_i$ ($b_i$) be the payoff to an $A$- ($B$-) player whose $n$ co-players include $i$ $A$-players, and let $\xi_i = a_i - b_i$ be the gain sequence. With $y$ the frequency of $A$, the internal equilibria of the replicator dynamics are the roots $y \in (0,1)$ of $\sum_{i=0}^n \xi_i\binom{n}{i}y^i(1-y)^{n-i} = 0$; with $x = y/(1-y)$ they are the positive roots of $P_n(x) = \sum_{i=0}^n \xi_i\binom{n}{i}x^i$. For random games with $\xi_i$ i.i.d. standard normal, the expected number of internal equilibria is half the expected number of real roots of $P_n$. More generally, for $\gamma > 0$ consider

$$P_n^{(\gamma)}(x) = \sum_{i=0}^n \xi_i\binom{n}{i}^{\gamma}x^i,$$

with $\xi_0,\dots,\xi_n$ i.i.d. standard normal. Let $N_n^{(\gamma)}$ be the number of real roots of $P_n^{(\gamma)}$ and $\mathbb E N_n^{(\gamma)}$ its expectation. The game polynomial is $\gamma = 1$.

**Theorem.** For every $\gamma > 0$, as $n \to \infty$,

$$\mathbb E N_n^{(\gamma)} \sim \sqrt{2\gamma n}.$$

In particular a random $(n+1)$-player two-strategy game has on average $\sim\sqrt{n/2}$ internal equilibria.

**Remark.** The theorem does not cover $\gamma = 0$, where $P_n^{(0)}(x) = \sum_{i=0}^n \xi_i x^i$ is the Kac polynomial. For it, with $N_n$ its number of real roots, the classical asymptotic $\mathbb E N_n \sim \frac{2}{\pi}\ln n$ is an earlier result that the source cites (A. Edelman and E. Kostlan, "How many zeros of a random polynomial are real?", Bull. Amer. Math. Soc. (N.S.) 32 (1995), 1–37). Set beside the theorem, it shows a discontinuity at $\gamma = 0$.

## Expansion

By the Kac–Rice formula, $\mathbb E N_n = \frac{1}{\pi}\int_{\mathbb R}\frac{\sqrt{A_n M_n - B_n^2}}{M_n}\,dx$. Here $M_n(x) = \sum_i c_i^2 x^{2i}$ is the variance of $P_n(x)$, where $c_i$ is the weight of $\xi_i x^i$, and $A_n, B_n$ are the corresponding second moments involving the derivative. For binomial-power coefficients and fixed $x \ne 0$ the sum $M_n$ is dominated by a Gaussian window of indices around $i \approx n |x|^{1/\gamma}/(1 + |x|^{1/\gamma})$. A Laplace-method evaluation of $M_n$ and $A_nM_n - B_n^2$ on that window, followed by integration over $x$, gives $\sqrt{2\gamma n}$; the region of small $x$ contributes only $o(\sqrt n)$. Equilibria of random multiplayer games are therefore far more numerous than for Kac-type polynomials but still a vanishing fraction of the $n$ possible.

## Sources

- V. H. Can, M. H. Duong and V. H. Pham, "On the expected number of real roots of random polynomials arising from evolutionary game theory", Communications in Mathematical Sciences 20 (2022), 1613–1636, <https://doi.org/10.4310/cms.2022.v20.n6.a7>; numbering as in arXiv:2010.14198: Theorem 1.2, first part of Eq. (1.9).
