# The quadratic fitness landscape of the nutrient model

Let $\gamma > 0$ be the maximal proliferation rate in both extreme environments, at the nutrient level $S = 0$ and as $S \to \infty$. For a real nutrient level $S$ let $\varphi(S) = \frac{1}{1+S}$ and $g(S) = \frac{S}{1+S} + \frac{1}{(1+S)^2}$, with the convention $a/0 = 0$, so that $\varphi(-1) = g(-1) = 0$, and, for a phenotype $x \in \mathbb{R}$, let $p(x, S) = \gamma\big(g(S) - (x - \varphi(S))^2\big)$, the net proliferation rate.

1. For every $S \ge 0$, $0 < \varphi(S) \le 1$; moreover $\varphi(0) = 1$, and $\varphi$ is strictly decreasing on $[0, \infty)$.
2. For every real $S$ and every real $x$, $p(x, S) \le \gamma g(S)$, with equality exactly when $x = \varphi(S)$.

For nutrient levels $S \ge 0$, $\varphi(S)$ is thus the fittest phenotype and $\gamma g(S)$ the maximal fitness, and low nutrient levels favour phenotypes near $1$.

## Sources

- A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini, T. Lorenzi, "Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating environments", Journal of Mathematical Biology 80 (2020) 775–807, <https://doi.org/10.1007/s00285-019-01441-5>, Section 2, (7)–(11) (not read; unverified).
