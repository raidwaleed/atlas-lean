# Stability of the prey-only equilibrium under inducible defence

In the [predator–prey model with inducible defence](predator-prey-model-with-inducible-defence.md), assume $\xi > \delta$ and $m > \xi/\delta - 1$. Then the equilibrium $(1, 0)$ is locally exponentially stable: there are $\rho, C, \lambda > 0$ such that every solution $x$ in $\mathbb{R}^2$ defined on $[0, \infty)$ with $\|x(0) - (1,0)\| < \rho$ satisfies

$$\|x(t) - (1,0)\| \le C e^{-\lambda t}\, \|x(0) - (1,0)\| \quad\text{for all } t \ge 0,$$

where $\|\cdot\|$ is the maximum norm. Moreover, for every initial state in $\mathbb{R}^2$ sufficiently close to $(1, 0)$ there is a solution defined on $[0, \infty)$.

See also [Predator invasion threshold in a predator–prey model with inducible defence](predator-invasion-threshold-under-inducible-defence.md) and [Unstable direction at the prey-only equilibrium under inducible defence](unstable-direction-at-the-prey-only-equilibrium-under-inducible-defence.md).

## Remarks

The source's claims beyond the statement above. If $\xi \le \delta$, then $\frac{\xi}{m+1} - \delta < 0$ for every $m > 0$ and predators never invade: the Jacobian matrix at $(1, 0)$ has the eigenvalues $-1$ and $\frac{\xi}{m+1} - \delta$.

## Sources

- Sangeeta Saha, Swadesh Pal and Roderick Melnik, "The Role of Inducible Defence in Ecological Models: Effects of Nonlocal Intraspecific Competition", *Studies in Applied Mathematics* 156 (2026), e70253, <https://doi.org/10.1111/sapm.70253>. Preprint version: arXiv:2411.10551 (2024), Section 2 (system (eq:det1), Theorems 2.1–2.2), <https://doi.org/10.48550/arXiv.2411.10551>.
