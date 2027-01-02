# Uniqueness of the stationary law of a constitutive promoter with segmented elongation

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md) with $L \ge 1$ segments, let the promoter be constitutive, that is, always on, so that polymerases are initiated at the constant rate $r \ge 0$. Let $k, d_m > 0$ and $d \ge 0$, and put $\mu = k/(k + d)$. Let $Q$ be a probability measure on $\mathbb Z_{\ge 0}^{L+1}$, the set of the vectors $x = (x_1, \dots, x_{L+1})$ of the counts $n_1, \dots, n_L, n$, and write $Q(x)$ for the mass of $x$, with $Q(x) = 0$ if a coordinate of $x$ is negative. Let $e_i$ be the $i$-th unit vector. Suppose that $Q$ satisfies the stationary master equation

$$r\,Q(x - e_1) + \sum_{i=1}^L k\,(x_i + 1)\,Q(x + e_i - e_{i+1}) + \sum_{i=1}^L d\,(x_i + 1)\,Q(x + e_i) + d_m\,(x_{L+1} + 1)\,Q(x + e_{L+1})$$

$$= \Big(r + (k + d)\sum_{i=1}^L x_i + d_m\,x_{L+1}\Big)\,Q(x)$$

for every $x \in \mathbb Z_{\ge 0}^{L+1}$. Then under $Q$ the counts $n_1, \dots, n_L, n$ are independent, and

$$n_i \sim \mathrm{Poisson}\Big(\frac rk\,\mu^i\Big) \quad (i = 1, \dots, L), \qquad n \sim \mathrm{Poisson}\Big(\frac r{d_m}\,\mu^L\Big).$$

See [Product of Poisson laws for a constitutive promoter with segmented elongation](product-of-poisson-laws-for-a-constitutive-promoter-with-segmented-elongation.md) and [Stationary law of segmented elongation as the inactivation rate vanishes](constitutive-promoter-with-segmented-elongation.md).

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2.2, constitutive limit following Equation (9) (not read; unverified), <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674). The uniqueness is derived here.
