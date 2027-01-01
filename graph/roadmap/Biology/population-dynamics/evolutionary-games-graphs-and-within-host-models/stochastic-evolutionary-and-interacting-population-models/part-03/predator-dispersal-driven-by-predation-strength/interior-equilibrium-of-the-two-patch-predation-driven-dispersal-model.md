# Interior equilibrium of the two-patch predation-driven dispersal model with equal death rates

Consider the [two-patch Rosenzweig–MacArthur model with predation-driven dispersal](two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md) with dispersal constants $\rho_1, \rho_2 \ge 0$ and equal death rates $d_1 = d_2 = d$. Write $r_1 = 1$, $r_2 = r$, and for $i = 1, 2$

$$\mu_i = \frac{d}{a_i - d}, \qquad \nu_i = \frac{r_i(K_i - \mu_i)(1 + \mu_i)}{a_iK_i} .$$

Suppose that $a_i > d$ and $\mu_i < K_i$ for $i = 1, 2$.

**Theorem.** The point $E^i = (\mu_1, \nu_1, \mu_2, \nu_2)$ is an equilibrium of the model, and its four coordinates are positive.

See [Stability of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal](stability-of-the-two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md), [instability criterion](instability-of-the-interior-equilibrium-in-the-two-patch-predation-driven-dispersal-model.md) and [balanced dispersal](balanced-dispersal-in-the-two-patch-predation-driven-dispersal-model.md) for its stability.

## Proof sketch

At $E^i$ the two attraction strengths satisfy $\frac{a_1\mu_1}{1 + \mu_1} = \frac{a_2\mu_2}{1 + \mu_2} = d$. So the dispersal terms are $\rho_1d(\nu_1\nu_2 - \nu_2\nu_1) = 0$ and $\rho_2d(\nu_2\nu_1 - \nu_1\nu_2) = 0$, and $(\mu_i, \nu_i)$ is an equilibrium of the two equations of patch $i$ without the dispersal term.

## Sources

- Y. Kang, S. K. Sasmal, K. Messan, *A two-patch prey-predator model with dispersal in predators driven by the strength of predation*, arXiv:1505.03820 (2015). <https://doi.org/10.48550/arXiv.1505.03820> — Theorem 3.6 (interior equilibrium and its stability). Published version: Mathematical Biosciences and Engineering 14(4) (2017), 843–880, <https://doi.org/10.3934/mbe.2017046>; locators above refer to the arXiv version.

## Related topics

- [Two-patch Rosenzweig–MacArthur model with predation-driven dispersal](two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md)
