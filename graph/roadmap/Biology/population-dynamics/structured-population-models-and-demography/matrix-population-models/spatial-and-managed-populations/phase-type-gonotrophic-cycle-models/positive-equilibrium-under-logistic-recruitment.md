# Positive equilibrium of the phase-type gonotrophic cycle model under logistic recruitment

Let $\vec\alpha \in \mathbb{R}^n$ be a probability vector (entries at least $0$ with the sum $1$), let $A$ be a real $n \times n$ matrix with entries $a_{ij} \ge 0$ for $i \ne j$, $a_{jj} < 0$ and row sums at most $0$, and let $\rho_J, \mu_J, \mu, \gamma_V, \gamma_R > 0$. Let $\phi \ge 0$ and $K_J > 0$. Consider the [phase-type gonotrophic cycle model](phase-type-gonotrophic-cycle-model.md) with the logistic recruitment $\varphi(V, J) = \phi(1 - J/K_J)V$, and let $\mathcal N_0$ be its [basic offspring number](basic-offspring-number-of-the-gonotrophic-cycle-model.md) for $\phi_V = \phi$ and $\phi_J = 0$. A *positive equilibrium* is a state $(J, \vec B, V, R)$ at which all right-hand sides of the model vanish, with $J > 0$ and with $V$, $R$ and the entries of $\vec B$ at least $0$.

**Theorem.** There is a positive equilibrium if and only if $\mathcal N_0 > 1$. In this case it is unique, and it has

$$J = K_J\Bigl(1 - \frac{1}{\mathcal N_0}\Bigr).$$

## Remarks

The existence and uniqueness criterion still holds when $\rho_J, \mu_J, \gamma_V, \gamma_R \ge 0$, $\mu > 0$ and $\rho_J + \mu_J > 0$, since the adult steady state gives the same juvenile balance.

## Sources

- K. J. Dahlin, M. A. Robert, L. M. Childs, "Once bitten, twice shy: a modeling framework for incorporating heterogeneous mosquito biting into transmission models", Bulletin of Mathematical Biology (2025), Eqs. (1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2, <https://doi.org/10.1007/s11538-025-01540-z>, PMCID PMC12528224.
