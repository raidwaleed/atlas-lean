# Predator extinction in the two-patch predation-driven dispersal model

Consider the [two-patch Rosenzweig–MacArthur model with predation-driven dispersal](two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md) with dispersal constants $\rho_1, \rho_2 \ge 0$. Suppose that, for $i = 1, 2$,

$$a_i > d_i \qquad\text{and}\qquad \mu_i = \frac{d_i}{a_i - d_i} > K_i .$$

**Theorem.**

1. The equilibrium $E = (K_1, 0, K_2, 0)$ is Lyapunov stable: for every $\varepsilon > 0$ there is $\delta > 0$ such that every solution $z$ of the model on $[0, \infty)$ with $\|z(0) - E\| < \delta$ satisfies $\|z(t) - E\| < \varepsilon$ for every $t \ge 0$, where $\|\cdot\|$ is the maximum norm.
2. Every solution $(x_1, y_1, x_2, y_2)$ on $[0, \infty)$ with $x_1(0), x_2(0) > 0$ and $y_1(0), y_2(0) \ge 0$ converges to $(K_1, 0, K_2, 0)$ as $t \to \infty$.
3. The model has no equilibrium with $x_1, y_1, x_2, y_2 > 0$.

## Proof sketch

The proof uses that $\limsup_{t \to \infty} x_i(t) \le K_i$, see [invariance and boundedness](invariance-and-boundedness-in-the-two-patch-predation-driven-dispersal-model.md), and that the predator growth $\frac{a_ix_i}{1 + x_i} - d_i$ is negative for $0 \le x_i < \mu_i$.

## Sources

- Y. Kang, S. K. Sasmal, K. Messan, *A two-patch prey-predator model with dispersal in predators driven by the strength of predation*, arXiv:1505.03820 (2015). <https://doi.org/10.48550/arXiv.1505.03820> — Theorems 3.2 and 3.5 (global stability of the predator-free state; no interior equilibrium). Published version: Mathematical Biosciences and Engineering 14(4) (2017), 843–880, <https://doi.org/10.3934/mbe.2017046>; locators above refer to the arXiv version.

## Related topics

- [Two-patch Rosenzweig–MacArthur model with predation-driven dispersal](two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md)
