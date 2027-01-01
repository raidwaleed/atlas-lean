# Global frequency of the delayed Kuramoto network

Let $N \ge 2$ phase oscillators with common natural frequency $\omega_0 \in \mathbb{R}$, coupling gain $g > 0$, adjacency coefficients $a_{ij} \in \{0,1\}$ with no self-coupling ($a_{ii} = 0$ for every $i$) and fixed conduction delays $\tau^0_{ij} \ge 0$ evolve by

$$
\frac{d\theta_i}{dt}(t) = \omega_0 + \frac{g}{N}\sum_{j=1}^N a_{ij}\,\sin\bigl(\theta_j(t-\tau^0_{ij}) - \theta_i(t)\bigr), \qquad t \ge 0, \quad 1 \le i \le N.
$$

Let $\Omega, b \in \mathbb{R}$. The in-phase functions $\theta_i(t) = \Omega t + b$ (for every $i$ and every $t \in \mathbb{R}$) solve this system if and only if $\Omega$ solves the scalar fixed-point equation

$$
\Omega = \omega_0 + \frac{g}{N}\sum_{j=1}^N a_{ij}\sin(-\Omega\tau^0_{ij})
$$

for every $i$.

The right-hand side depends on $i$ only through the delays $\tau^0_{ij}$ with $a_{ij} = 1$, counted with multiplicity. So if these are the same for every $i$, the $N$ equations are the same equation. This is not part of the formal statement.

## Remarks

See [Frequency bounds for in-phase solutions of the delayed Kuramoto network](frequency-bounds-for-in-phase-solutions-of-the-delayed-kuramoto-network.md).

See [In-phase solutions of the delayed Kuramoto network with equal delay profiles](in-phase-solutions-of-the-delayed-kuramoto-network-with-equal-delay-profiles.md).

See [Linearization of the delayed Kuramoto network at in-phase functions](linearization-of-the-delayed-kuramoto-network-at-in-phase-functions.md).

See [Characteristic roots of the linearized delayed Kuramoto network](characteristic-roots-of-the-linearized-delayed-kuramoto-network.md).

See [Linear stability of in-phase solutions of the delayed Kuramoto network](linear-stability-of-in-phase-solutions-of-the-delayed-kuramoto-network.md).

## Proof sketch

Substitute $\theta_i(t) = \Omega t + b$ into the system: the left side is $\Omega$, and $\theta_j(t-\tau^0_{ij}) - \theta_i(t) = -\Omega\tau^0_{ij}$.

## Sources

- S. H. Park and J. Lefebvre, "Synchronization and resilience in the Kuramoto white matter network model with adaptive state-dependent delays", Journal of Mathematical Neuroscience 10 (2020) 16, <https://doi.org/10.1186/s13408-020-00091-y>, PMCID PMC7494726. Section "Synchronized state and stability with plastic delays", Eqs. (15)–(17) (the non-plastic case $\kappa = 0$).
