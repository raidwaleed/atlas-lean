# Balanced dispersal in the two-patch predation-driven dispersal model

Consider the [two-patch Rosenzweig–MacArthur model with predation-driven dispersal](two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md) with dispersal constants $\rho_1, \rho_2 \ge 0$ and equal death rates $d_1 = d_2 = d$. Write $r_1 = 1$, $r_2 = r$, and for $i = 1, 2$

$$\mu_i = \frac{d}{a_i - d}, \qquad \nu_i = \frac{r_i(K_i - \mu_i)(1 + \mu_i)}{a_iK_i} .$$

Suppose that $a_i > d$ and $\mu_i < K_i$ for $i = 1, 2$, and let $E^i = (\mu_1, \nu_1, \mu_2, \nu_2)$ be the [interior equilibrium](interior-equilibrium-of-the-two-patch-predation-driven-dispersal-model.md).

**Theorem.** Suppose that

$$
\frac{\mu_1(K_1a_1 - a_1 - K_1d - d)}{a_1K_1} + \frac{r\mu_2(K_2a_2 - a_2 - K_2d - d)}{a_2K_2} < 0 .
$$

Then for every sufficiently large $R$, with the dispersal constants

$$\rho_1 = R\mu_1(1 + \mu_1), \qquad \rho_2 = R\mu_2(1 + \mu_2),$$

the equilibrium $E^i$ is locally exponentially stable: there are $\varepsilon, C, \alpha > 0$ such that every solution $z$ of the model on $[0, \infty)$ with $\|z(0) - E^i\| < \varepsilon$ satisfies $\|z(t) - E^i\| \le Ce^{-\alpha t}\|z(0) - E^i\|$ for every $t \ge 0$, where $\|\cdot\|$ is the maximum norm.

See [stabilization by large dispersal constants](stabilization-by-large-dispersal-constants-in-the-two-patch-predation-driven-dispersal-model.md) for other dispersal constants.

## Proof sketch

The term $\frac{r_i\mu_i(K_ia_i - a_i - K_id - d)}{a_iK_i}$ is positive if and only if $\mu_i < \frac{K_i - 1}{2}$. The sum of the two terms is the trace of the Jacobian matrix at $E^i$. For these dispersal constants the Routh–Hurwitz conditions of the $4 \times 4$ Jacobian matrix hold for every sufficiently large $R$.

## Sources

- Y. Kang, S. K. Sasmal, K. Messan, *A two-patch prey-predator model with dispersal in predators driven by the strength of predation*, arXiv:1505.03820 (2015). <https://doi.org/10.48550/arXiv.1505.03820> — Theorem 3.6 (interior equilibrium and its stability). Published version: Mathematical Biosciences and Engineering 14(4) (2017), 843–880, <https://doi.org/10.3934/mbe.2017046>; locators above refer to the arXiv version.

## Related topics

- [Two-patch Rosenzweig–MacArthur model with predation-driven dispersal](two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md)
- [Interior equilibrium of the two-patch predation-driven dispersal model with equal death rates](interior-equilibrium-of-the-two-patch-predation-driven-dispersal-model.md)
