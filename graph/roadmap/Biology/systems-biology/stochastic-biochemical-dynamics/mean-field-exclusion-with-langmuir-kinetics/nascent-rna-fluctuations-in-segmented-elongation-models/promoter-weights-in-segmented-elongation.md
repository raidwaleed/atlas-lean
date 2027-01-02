# Promoter weights in segmented elongation

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md) with $L \ge 1$ segments, let $s_u, k, d_m > 0$ and $s_b, r, d \ge 0$, and put

$$\alpha = \frac{k + d}{k + d + s_u + s_b}, \qquad \theta = \frac{d_m}{d_m + s_u + s_b}.$$

With the numbers $w_{ij}$ of [Lyapunov equation of a telegraph promoter with segmented elongation](lyapunov-equation-of-a-telegraph-promoter-with-segmented-elongation.md),

$$w_{0i} = \alpha^i \quad (0 \le i \le L), \qquad w_{0,L+1} = \theta\,\alpha^L.$$

## Remarks

The source's claims beyond the statement above. For the numbers $m_j$ and $c_{ij}$, which are defined on the page linked above, the definition of $c_{ij}$ and the weights above give

$$c_{00} = m_0^2\,\frac{s_b}{s_u}, \qquad c_{0i} = m_0 m_i\,\frac{s_b}{s_u}\,\alpha^i \quad (1 \le i \le L), \qquad c_{0,L+1} = m_0 m_{L+1}\,\frac{s_b}{s_u}\,\theta\,\alpha^L.$$

These are the source's Equations (4a)–(4c) (not read; unverified). See [Means and covariances of the promoter state and the counts in segmented elongation](means-and-covariances-in-segmented-elongation.md) for the hypotheses under which $c_{0j}$ is the covariance of the promoter state $n_0$ with $n_j$.

For $1 \le i < L$ one has $m_{i+1} = \frac{k}{k + d}\,m_i$, so these formulas give $c_{0,i+1} = \frac{\alpha k}{k + d}\,c_{0i}$. For $i = 0$ the factor is $\frac{\alpha r}{k + d}$.

With $\eta = s_u/(s_u + s_b)$, that is, $\eta = m_0$, one has $c_{00} = \eta(1 - \eta)$, the variance of a Bernoulli variable with mean $\eta$ (not read; unverified). For $r, s_b > 0$ the ratio $c_{0i}/(m_0 m_i) = \frac{s_b}{s_u}\,\alpha^i$, $1 \le i \le L$, decays along the gene by the factor $\alpha < 1$ per segment, the ratio of the segment-exit rate $k + d$ to the sum $k + d + s_u + s_b$ of segment-exit and switching rates. With $s_b/s_u$ fixed, slow switching ($\alpha \to 1$) makes this ratio tend to the same number for all segments, and fast switching ($\alpha \to 0$) makes it tend to $0$ (not read; unverified).

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2.2, Proposition 2, Equations (4a)–(4c) (not read; unverified), <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674).
