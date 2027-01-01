# In-phase solutions of the delayed Kuramoto network with equal delay profiles

Take the [delayed Kuramoto network](global-frequency-and-linear-stability-of-the-delayed-kuramoto-network.md) of $N \ge 2$ oscillators with natural frequency $\omega_0$, gain $g > 0$, coefficients $a_{ij} \in \{0,1\}$ with $a_{ii} = 0$, and delays $\tau^0_{ij} \ge 0$. Suppose that every row of $(a_{ij})$ has the same delay profile: the family of the delays $\tau^0_{ij}$ over the $j$ with $a_{ij} = 1$, counted with multiplicity, is the same for every $i$. Then there is $\Omega \in [\omega_0 - g, \omega_0 + g]$ such that for every $b \in \mathbb{R}$ the in-phase functions $\theta_i(t) = \Omega t + b$ (for every $i$ and every $t \in \mathbb{R}$) solve the system of the network for $t \ge 0$.

## Remarks

See [Global frequency of the delayed Kuramoto network](global-frequency-and-linear-stability-of-the-delayed-kuramoto-network.md) for the equation that $\Omega$ solves.

## Proof sketch

The right-hand side of the fixed-point equation

$$
\Omega = \omega_0 + \frac{g}{N}\sum_{j=1}^N a_{ij}\sin(-\Omega\tau^0_{ij})
$$

is the same for every $i$. It is a continuous function of $\Omega$ with values in $[\omega_0 - g, \omega_0 + g]$, so by the intermediate value theorem it has a fixed point in this interval.

## Sources

- S. H. Park and J. Lefebvre, "Synchronization and resilience in the Kuramoto white matter network model with adaptive state-dependent delays", Journal of Mathematical Neuroscience 10 (2020) 16, <https://doi.org/10.1186/s13408-020-00091-y>, PMCID PMC7494726. Section "Synchronized state and stability with plastic delays", Eqs. (15)–(17) (the non-plastic case $\kappa = 0$).
