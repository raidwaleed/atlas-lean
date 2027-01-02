# Two-patch Rosenzweig–MacArthur model with predation-driven dispersal

Prey $x_i$ (immobile) and predators $y_i$ live in patches $i = 1, 2$. The *two-patch Rosenzweig–MacArthur model with predation-driven dispersal* is the system

$$
\begin{aligned}
\frac{dx_1}{dt} &= x_1\Big(1-\frac{x_1}{K_1}\Big) - \frac{a_1x_1y_1}{1+x_1},\\
\frac{dy_1}{dt} &= \frac{a_1x_1y_1}{1+x_1} - d_1y_1 + \rho_1\Big(\frac{a_1x_1y_1}{1+x_1}\,y_2 - \frac{a_2x_2y_2}{1+x_2}\,y_1\Big),\\
\frac{dx_2}{dt} &= r x_2\Big(1-\frac{x_2}{K_2}\Big) - \frac{a_2x_2y_2}{1+x_2},\\
\frac{dy_2}{dt} &= \frac{a_2x_2y_2}{1+x_2} - d_2y_2 + \rho_2\Big(\frac{a_2x_2y_2}{1+x_2}\,y_1 - \frac{a_1x_1y_1}{1+x_1}\,y_2\Big),
\end{aligned}
$$

for the state $(x_1, y_1, x_2, y_2) \in \mathbb R^4$ with $x_1, x_2 \ne -1$, with parameters $r, a_i, K_i, d_i > 0$ and dispersal constants $\rho_1, \rho_2 \ge 0$.

## Remarks

For nonnegative densities, predators leave patch $i$, each at a rate proportional to the predation term in the other patch $j$: the equation of $y_i$ has the loss $\rho_i\,\frac{a_jx_jy_j}{1+x_j}\,y_i$ and the gain $\rho_i\,\frac{a_ix_iy_i}{1+x_i}\,y_j$. For $\rho_1 \ne \rho_2$ the gain of one patch is in general not the loss of the other. For $\rho_1 = \rho_2$ what leaves one patch arrives in the other: predators leave patch $i$ for patch $j$ at a rate proportional to the predation term in patch $j$.

The source's claims beyond the statement above. Write $r_1 = 1$ and $r_2 = r$. For $a_i > d_i$ let $\mu_i = \frac{d_i}{a_i - d_i}$ and $\nu_i = \frac{r_i(K_i - \mu_i)(1 + \mu_i)}{a_iK_i}$. For $\mu_i < K_i$ the isolated patch $i$, that is, its two equations without the dispersal term, has the interior equilibrium $(\mu_i, \nu_i)$. For $\frac{K_i - 1}{2} < \mu_i < K_i$ this equilibrium is Lyapunov stable and attracts every solution with positive initial densities. For $0 < \mu_i < \frac{K_i - 1}{2}$ it is surrounded by a limit cycle that is orbitally stable and attracts every solution with positive initial densities other than the equilibrium (Hopf bifurcation at $\mu_i = \frac{K_i - 1}{2}$).

## Sources

- Y. Kang, S. K. Sasmal, K. Messan, *A two-patch prey-predator model with dispersal in predators driven by the strength of predation*, arXiv:1505.03820 (2015). <https://doi.org/10.48550/arXiv.1505.03820> — Theorem 2.1 (basic properties and single-patch dynamics). Published version: Mathematical Biosciences and Engineering 14(4) (2017), 843–880, <https://doi.org/10.3934/mbe.2017046>; locators above refer to the arXiv version.

## Related topics

- [Invariance and boundedness in the two-patch predation-driven dispersal model](invariance-and-boundedness-in-the-two-patch-predation-driven-dispersal-model.md)
- [Predator extinction in the two-patch predation-driven dispersal model](predator-extinction-in-the-two-patch-predation-driven-dispersal-model.md)
- [Interior equilibrium of the two-patch predation-driven dispersal model with equal death rates](interior-equilibrium-of-the-two-patch-predation-driven-dispersal-model.md)
- [Stability of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal](stability-of-the-two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md)
