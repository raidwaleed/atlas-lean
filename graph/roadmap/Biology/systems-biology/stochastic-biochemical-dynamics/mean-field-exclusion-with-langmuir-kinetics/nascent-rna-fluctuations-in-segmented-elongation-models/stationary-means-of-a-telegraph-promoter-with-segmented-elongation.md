# Stationary means of a telegraph promoter with segmented elongation

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md), let $k, d_m > 0$ and $s_u, s_b, r, d \ge 0$ with $s_u + s_b > 0$. With $\eta = s_u/(s_u + s_b)$, $\mu = k/(k + d)$, $\rho_k = r/k$ and $\rho = r/d_m$, the stationary means are

$$\langle n_0 \rangle = \eta, \qquad \langle n_i \rangle = \eta \rho_k \mu^i \quad (i = 1, \dots, L), \qquad \langle n \rangle = \eta \rho \mu^L,$$

so the mean total nascent RNA is

$$\sum_{i=1}^L \langle n_i \rangle = \eta \rho_k \sum_{i=1}^L \mu^i.$$

For $d > 0$ this is $\eta \rho_k \mu (1 - \mu^L)/(1 - \mu)$. For $d = 0$ we have $\mu = 1$, and it is $\eta r L/k$, which is also the limit of the values for $d > 0$ as $d \to 0$.

For $s_u = 0 < s_b$ the off state with no transcripts is absorbing, and the formulas still hold: all these means are zero.

## Depends on

- [The telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md)

## Proof depends on

None.

## Expansion

The mean equations $0 = s_u(1 - \langle n_0\rangle) - s_b \langle n_0 \rangle$, $0 = r\langle n_0 \rangle - (k + d)\langle n_1 \rangle$, $0 = k\langle n_{i-1}\rangle - (k + d)\langle n_i \rangle$, $0 = k \langle n_L \rangle - d_m \langle n \rangle$ form a triangular system solved recursively, giving the geometric profile $\mu^i$ along the gene. The equations hold for a stationary law with finite means under which the generator applied to each coordinate has mean $0$.

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2, Propositions 1 and 2, Equations (2)–(8), <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674).
