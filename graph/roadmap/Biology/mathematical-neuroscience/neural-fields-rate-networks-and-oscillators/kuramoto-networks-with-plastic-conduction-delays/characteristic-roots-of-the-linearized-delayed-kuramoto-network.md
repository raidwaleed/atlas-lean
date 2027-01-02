# Characteristic roots of the linearized delayed Kuramoto network

Take the [delayed Kuramoto network](global-frequency-and-linear-stability-of-the-delayed-kuramoto-network.md) of $N \ge 2$ oscillators with natural frequency $\omega_0$, gain $g > 0$, coefficients $a_{ij} \in \{0,1\}$ with $a_{ii} = 0$, and delays $\tau^0_{ij} \ge 0$. For $\Omega \in \mathbb{R}$ consider the linear delay system

$$
\frac{d\epsilon_i}{dt}(t) = \frac{g}{N}\sum_{j=1}^N a_{ij}\cos(\Omega\tau^0_{ij})\bigl(\epsilon_j(t-\tau^0_{ij}) - \epsilon_i(t)\bigr), \qquad t \ge 0, \quad 1 \le i \le N,
$$

for complex-valued functions $\epsilon_i$ on $\mathbb{R}$, and for $\lambda \in \mathbb{C}$ the $N \times N$ matrix $M_\lambda$ with the entries

$$
(M_\lambda)_{ii} = \lambda + \frac{g}{N}\sum_{j=1}^N a_{ij}\cos(\Omega\tau^0_{ij}), \qquad (M_\lambda)_{ij} = -\frac{g}{N}\,a_{ij}\cos(\Omega\tau^0_{ij})\,e^{-\lambda\tau^0_{ij}} \quad (i \ne j) .
$$

There is a nonzero vector $v \in \mathbb{C}^N$ for which $\epsilon_i(t) = v_i e^{\lambda t}$ solves the linear system if and only if $\det M_\lambda = 0$. A number $\lambda$ with $\det M_\lambda = 0$ is called a *characteristic root*.

## Remarks

The source's claims beyond the statement above. The vector $v = (1,\dots,1)$ always gives $\lambda = 0$, reflecting the rotational invariance $\theta_i \mapsto \theta_i + c$.

The source's model, Eq. (1), sums over all $j$ and does not exclude $a_{ii} = 1$, but the diagonal of its matrix, Eq. (17), printed as $\lambda + \frac{g}{N}\sum_j a_{ij}\cos(\Omega\tau^0_{ij})$, omits the $j = i$ term $-\frac{g}{N}a_{ii}\cos(\Omega\tau^0_{ii})e^{-\lambda\tau^0_{ii}}$ of the linear delay system; the page therefore assumes no self-coupling, under which Eq. (17) holds as printed.

See [Linearization of the delayed Kuramoto network at in-phase functions](linearization-of-the-delayed-kuramoto-network-at-in-phase-functions.md).

See [Characteristic Matrix](characteristic-matrix.md) and [Linear Field](linear-field.md) for the matrix and the linear system when self-coupling is allowed.

See [Global frequency of the delayed Kuramoto network](global-frequency-and-linear-stability-of-the-delayed-kuramoto-network.md).

See [Linear stability of in-phase solutions of the delayed Kuramoto network](linear-stability-of-in-phase-solutions-of-the-delayed-kuramoto-network.md).

## Proof sketch

The ansatz $\epsilon_i(t) = v_i e^{\lambda t}$ turns the linear system into $M_\lambda v = 0$. This equation has a nonzero solution $v$ if and only if $\det M_\lambda = 0$.

## Sources

- S. H. Park and J. Lefebvre, "Synchronization and resilience in the Kuramoto white matter network model with adaptive state-dependent delays", Journal of Mathematical Neuroscience 10 (2020) 16, <https://doi.org/10.1186/s13408-020-00091-y>, PMCID PMC7494726. Section "Synchronized state and stability with plastic delays", Eqs. (15)–(17) (the non-plastic case $\kappa = 0$).
