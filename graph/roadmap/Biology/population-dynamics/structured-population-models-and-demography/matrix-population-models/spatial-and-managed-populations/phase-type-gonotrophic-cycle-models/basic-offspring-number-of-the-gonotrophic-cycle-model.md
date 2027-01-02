# Basic offspring number of the phase-type gonotrophic cycle model

Let $\vec\alpha \in \mathbb{R}^n$, $A$ and $\rho_J, \mu_J, \mu, \gamma_V, \gamma_R$ be parameters of the [phase-type gonotrophic cycle model](phase-type-gonotrophic-cycle-model.md), let $\vec 1$ be the vector of $n$ ones and $I$ the $n \times n$ identity matrix, and let $\phi_V$ and $\phi_J$ be real numbers. Define

$$\tau = \vec\alpha^{T}(\mu I - A)^{-1}(-A\vec 1), \qquad n_G = \left(1 - \tau\,\frac{\gamma_V}{\mu + \gamma_V}\,\frac{\gamma_R}{\mu + \gamma_R}\right)^{-1}.$$

The **basic offspring number** is

$$\mathcal N_0 = \tau \times \frac{\phi_V}{\mu + \gamma_V} \times \frac{\rho_J}{\rho_J + \mu_J - \phi_J} \times n_G.$$

Here the inverse of a singular matrix is read as the zero matrix, and the inverse of $0$ and a quotient with denominator $0$ as $0$.

## Remarks

The source's claims beyond the statement above. In the model $\phi_V = \partial_V\varphi(0,0)$ and $\phi_J = \partial_J\varphi(0,0)$ for the recruitment $\varphi(V, J)$, the vector $\vec\alpha$ and the matrix $A$ give the phase-type law of the biting time, and the rates are positive. Then $\tau$ is the probability of leaving the biting state alive, and $n_G$ is the expected number of gonotrophic cycles begun.

The four factors follow one adult through a gonotrophic cycle: survive and complete blood-feeding ($\tau$, computed from the phase-type law of the minimum of the biting time and an $\mathrm{Exp}(\mu)$ death time, which is again phase-type with matrix $A - \mu I$); for $\phi_V \ge 0$, lay on average $\phi_V/(\mu + \gamma_V)$ eggs during oviposition in the linearization at extinction; each egg survives to adulthood with probability $\rho_J/(\rho_J + \mu_J - \phi_J)$ when $\phi_J \le 0$, where $-\phi_J$ is counted as a further loss rate; and the number of cycles begun, the first one included, is geometric with mean $n_G$. Choosing $(\vec\alpha, A)$ empirically from gonotrophic-cycle data, phenomenologically as an Erlang law, or mechanistically from host-seeking, probing and interruption stages changes $\tau$ and $n_G$ but not this formula. The same structure carries into the host–vector $R_0$, where multiple biting raises the contact rate but can lengthen the cycle and lower survival, so its effect on $R_0$ is not monotone.

See [Stability of extinction with phase-type biting dwell times](basic-offspring-number-with-phase-type-biting-dwell-times.md) for the threshold $\mathcal N_0 = 1$, and [Positive equilibrium of the phase-type gonotrophic cycle model under logistic recruitment](positive-equilibrium-under-logistic-recruitment.md) and [Positive equilibria of the phase-type gonotrophic cycle model under linear recruitment](positive-equilibria-under-linear-recruitment.md) for the equilibria with juveniles.

## Sources

- K. J. Dahlin, M. A. Robert, L. M. Childs, "Once bitten, twice shy: a modeling framework for incorporating heterogeneous mosquito biting into transmission models", Bulletin of Mathematical Biology (2025), Eqs. (1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2, <https://doi.org/10.1007/s11538-025-01540-z>, PMCID PMC12528224.
