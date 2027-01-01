# Second moments of a telegraph promoter with segmented elongation

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md), let $s_u, k, d_m > 0$ and $s_b, r, d \ge 0$. With the [stationary means](stationary-means-of-a-telegraph-promoter-with-segmented-elongation.md) $\langle n_0\rangle$, $\langle n_i\rangle$ and $\langle n\rangle$, let $\tau_p = 1/(k + d)$, $\tau_g = 1/(s_u + s_b)$, $\tau_m = 1/d_m$, $\alpha = 1/(1 + \tau_p/\tau_g)$, $\theta = 1/(1 + \tau_m/\tau_g)$ and $\beta = s_b/s_u$. The stationary covariance matrix $C$ of $(n_0, n_1, \dots, n_L, n)$ is the unique solution of the Lyapunov equation

$$J C + C J^\top + D = 0,$$

with $J$ the Jacobian of the mean dynamics and $D = S\, \mathrm{Diag}(f)\, S^\top$ ($S$ the stoichiometric matrix, $f$ the reaction rates at the stationary means); this is exact, not an approximation, because all propensities are linear. In particular

$$\mathrm{Var}(n_0) = \langle n_0 \rangle^2 \beta, \qquad \mathrm{Cov}(n_0, n_i) = \langle n_0 \rangle \langle n_i \rangle\, \alpha \beta\, \alpha^{i-1}, \qquad \mathrm{Cov}(n_0, n) = \langle n_0 \rangle \langle n \rangle\, \alpha \beta\, \theta \alpha^{L-1},$$

and every variance has the form "Poisson term plus promoter term", e.g. $\mathrm{Var}(n) = \langle n \rangle + \langle n \rangle^2 \alpha \beta f_{MM}$ with an explicit function $f_{MM}$ of $\alpha, \theta$, $\tau_p/\tau_m$ and $L$.

Only the parameter $\beta$ needs $s_u > 0$. For $s_u = 0 < s_b$ the off state with no transcripts is absorbing, and $C = 0$.

## Depends on

- [The telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md)
- [Stationary means of a telegraph promoter with segmented elongation](stationary-means-of-a-telegraph-promoter-with-segmented-elongation.md)

## Proof depends on

None.

## Expansion

This page is provisional. That the Lyapunov equation has exactly one solution, with these entries, is a statement on matrices. That the stationary covariance matrix satisfies it needs more: a stationary law exists, it has finite second moments, and the generator applied to the coordinates and to the products of two centred coordinates has mean $0$ under it. A good expansion states these conditions as hypotheses or derives them for this model, on a page of their own, and gives the variances with an explicit formula.

With $\eta$ as on the page of the stationary means, the Bernoulli promoter has $\mathrm{Var}(n_0) = \eta(1 - \eta) = \eta^2 s_b/s_u$. Promoter-induced covariance satisfies $\mathrm{Cov}(n_0, n_{i+1}) = \frac{\alpha k}{k + d}\,\mathrm{Cov}(n_0, n_i)$; divided by the segment mean, when that mean is positive, it decays along the gene by the factor $\alpha < 1$ per segment, the ratio of the segment-exit rate $k + d$ to the sum $k + d + s_u + s_b$ of segment-exit and switching rates: slow switching ($\alpha \to 1$) correlates the whole gene, fast switching decorrelates it. The general $\mathrm{Cov}(n_i, n_j)$ involves a Gauss hypergeometric function of $1/(2\alpha)$, and the total nascent count $\sum_i n_i$, when its mean is positive, inherits its Fano factor from these covariances. In the bursty limit $r, s_b \to \infty$ with burst size $b = r/s_b$ fixed, the expressions simplify to burst-size-weighted binomial-coefficient sums.

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2, Propositions 1 and 2, Equations (2)–(8), and Appendix A, <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674).
