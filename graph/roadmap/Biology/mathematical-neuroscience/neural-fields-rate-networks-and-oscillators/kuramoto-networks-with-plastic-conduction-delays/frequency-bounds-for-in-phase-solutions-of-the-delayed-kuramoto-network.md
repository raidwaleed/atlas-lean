# Frequency bounds for in-phase solutions of the delayed Kuramoto network

Take the [delayed Kuramoto network](global-frequency-and-linear-stability-of-the-delayed-kuramoto-network.md) of $N \ge 2$ oscillators with natural frequency $\omega_0$, gain $g > 0$, coefficients $a_{ij} \in \{0,1\}$ with $a_{ii} = 0$, and delays $\tau^0_{ij} \ge 0$. Let $\Omega, b \in \mathbb{R}$. If the in-phase functions $\theta_i(t) = \Omega t + b$ (for every $i$ and every $t \in \mathbb{R}$) solve the system of the network for $t \ge 0$, then $\Omega \in [\omega_0 - g, \omega_0 + g]$.

## Remarks

See [Global frequency of the delayed Kuramoto network](global-frequency-and-linear-stability-of-the-delayed-kuramoto-network.md).

## Proof sketch

By the fixed-point equation for $\Omega$, the number $\Omega - \omega_0$ is $\frac{g}{N}$ times a sum of at most $N$ sines.

## Sources

- S. H. Park and J. Lefebvre, "Synchronization and resilience in the Kuramoto white matter network model with adaptive state-dependent delays", Journal of Mathematical Neuroscience 10 (2020) 16, <https://doi.org/10.1186/s13408-020-00091-y>, PMCID PMC7494726. Section "Synchronized state and stability with plastic delays", Eqs. (15)–(17) (the non-plastic case $\kappa = 0$).
