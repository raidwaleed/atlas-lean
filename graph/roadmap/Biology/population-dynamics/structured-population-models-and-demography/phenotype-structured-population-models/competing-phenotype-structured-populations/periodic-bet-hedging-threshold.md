# Bet-hedging threshold for competing phenotype-structured populations

Let $\gamma, d, T > 0$ be the maximal proliferation rate, the competition rate and a period, let $\beta_1, \beta_2 > 0$ be the rates of spontaneous phenotypic variation of two populations $1$ and $2$, and let $S : \mathbb{R} \to \mathbb{R}$ be a continuous, $T$-periodic nutrient level with $S \ge 0$. Here $\varphi(t) = \frac{1}{1+S(t)}$ is the fittest phenotype and $g(t) = \frac{S(t)}{1+S(t)} + \frac{1}{(1+S(t))^2}$ the rescaled maximal fitness at the nutrient level $S(t)$. For $i \in \{1, 2\}$ let $\rho_i, \mu_i, v_i$ be real functions with $v_i(0) > 0$, $\rho_i(0) > 0$ and, for every $t \ge 0$,

$$v_i' = 2(\gamma - \beta_i v_i^2), \qquad \mu_i' = \frac{2\gamma}{v_i}(\varphi - \mu_i), \qquad \rho_i' = \Big(\gamma g - \frac{\gamma}{v_i} - \gamma(\mu_i - \varphi)^2 - d(\rho_1 + \rho_2)\Big)\rho_i ,$$

the equations of the mass $\rho_i$, the mean $\mu_i$ and the inverse variance $v_i$ of a Gaussian phenotype distribution (see [Gaussian profiles solve the phenotype-structured model](gaussian-profiles-solve-the-phenotype-structured-model.md)). Let $u_i$ be a $T$-periodic solution of $u_i' = 2\sqrt{\gamma\beta_i}\,(\varphi - u_i)$ on $\mathbb{R}$ (there is exactly one, by [the mean phenotype in a periodic environment](mean-phenotype-in-a-periodic-environment.md)), and put

$$\Lambda_i = \sqrt{\gamma\beta_i} + \frac{\gamma}{T}\int_0^T (u_i - \varphi)^2, \qquad G = \frac{\gamma}{T}\int_0^T g .$$

1. If $\Lambda_1 \ge G$ and $\Lambda_2 \ge G$, then $\rho_1(t) \to 0$ and $\rho_2(t) \to 0$ as $t \to \infty$.
2. If $\Lambda_1 < \Lambda_2$ and $\Lambda_1 < G$, then $\rho_2(t) \to 0$, and there is a positive $T$-periodic solution $w$ of $w' = \big(\gamma g - \sqrt{\gamma\beta_1} - \gamma(u_1 - \varphi)^2 - dw\big)w$ on $\mathbb{R}$ with $\frac{1}{T}\int_0^T w = \frac{G - \Lambda_1}{d}$ such that $\rho_1(t) - w(t) \to 0$, $\mu_1(t) - u_1(t) \to 0$ and $1/v_1(t) \to \sqrt{\beta_1/\gamma}$.

The case $\Lambda_2 < \Lambda_1$ is item 2 with the populations exchanged; the statement says nothing about the case $\Lambda_1 = \Lambda_2 < G$.

## Remarks

The source's claims beyond the statement above.

The source takes the nutrient level Lipschitz continuous and states the result for the Gaussian solutions of the phenotype-structured model, with the surviving population the one of smaller $\Lambda_i$ (Theorem 4 (not read; unverified)). $\Lambda_i$ is the long-run fitness cost of population $i$: $\sqrt{\gamma\beta_i}$ is the variance load of maintaining phenotypic spread, and the integral is the lag load from tracking the oscillating optimum with response rate $2\sqrt{\gamma\beta_i}$. In a [constant environment](persistence-and-extinction-in-a-constant-environment.md) the lag load vanishes, and of two populations with different variabilities only the less variable one can survive, which it does exactly when its $\Lambda_i < G$; under fast or large fluctuations, the more variable population lags less and can win, a form of bet-hedging.

## Sources

- A. Ardaševa, R. A. Gatenby, A. R. A. Anderson, H. M. Byrne, P. K. Maini, T. Lorenzi, "Evolutionary dynamics of competing phenotype-structured populations in periodically fluctuating environments", Journal of Mathematical Biology 80 (2020) 775–807, <https://doi.org/10.1007/s00285-019-01441-5>, Section 3, Lemma 2, (52)–(56), and Theorem 4, (57)–(61) (not read; unverified).
