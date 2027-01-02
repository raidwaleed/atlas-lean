# Linear stability of in-phase solutions of the delayed Kuramoto network

Take the [delayed Kuramoto network](global-frequency-and-linear-stability-of-the-delayed-kuramoto-network.md) of $N \ge 2$ oscillators with natural frequency $\omega_0$, gain $g > 0$, coefficients $a_{ij} \in \{0,1\}$ with $a_{ii} = 0$, and delays $\tau^0_{ij} \ge 0$, and for $\Omega \in \mathbb{R}$ and $\lambda \in \mathbb{C}$ let $M_\lambda$ be the $N \times N$ matrix with the entries

$$
(M_\lambda)_{ii} = \lambda + \frac{g}{N}\sum_{j=1}^N a_{ij}\cos(\Omega\tau^0_{ij}), \qquad (M_\lambda)_{ij} = -\frac{g}{N}\,a_{ij}\cos(\Omega\tau^0_{ij})\,e^{-\lambda\tau^0_{ij}} \quad (i \ne j) .
$$

An in-phase solution $\theta_i(t) = \Omega t$ of the network is called *linearly stable* when every root of $\det M_\lambda = 0$ other than the neutral root $\lambda = 0$ (common phase shift) has $\operatorname{Re}\lambda < 0$.

If $\cos(\Omega\tau^0_{ij}) > 0$ for all $i, j$ with $a_{ij} = 1$, then every root $\lambda \ne 0$ of $\det M_\lambda = 0$ has $\operatorname{Re}\lambda < 0$. In particular, an in-phase solution $\theta_i(t) = \Omega t$ is then linearly stable.

## Remarks

The source's claims beyond the statement above. The source obtains the condition on the cosines from a Lyapunov functional.

See [Global frequency of the delayed Kuramoto network](global-frequency-and-linear-stability-of-the-delayed-kuramoto-network.md).

See [Characteristic roots of the linearized delayed Kuramoto network](characteristic-roots-of-the-linearized-delayed-kuramoto-network.md).

## Proof sketch

Let $\det M_\lambda = 0$ and $\operatorname{Re}\lambda \ge 0$, take $v \ne 0$ with $M_\lambda v = 0$, and let $i$ be an index with the largest $|v_i|$. Put $c_j = \frac{g}{N} a_{ij}\cos(\Omega\tau^0_{ij}) \ge 0$ and $W = \sum_j c_j$. Row $i$ reads $(\lambda + W) v_i = \sum_j c_j e^{-\lambda\tau^0_{ij}} v_j$, so $|\lambda + W| \le W$. Since $|\lambda + W|^2 = |\lambda|^2 + 2W\operatorname{Re}\lambda + W^2$, this gives $\lambda = 0$.

## Sources

- S. H. Park and J. Lefebvre, "Synchronization and resilience in the Kuramoto white matter network model with adaptive state-dependent delays", Journal of Mathematical Neuroscience 10 (2020) 16, <https://doi.org/10.1186/s13408-020-00091-y>, PMCID PMC7494726. Section "Synchronized state and stability with plastic delays", Eqs. (15)–(17) (the non-plastic case $\kappa = 0$).
