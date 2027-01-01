# Second moments of a telegraph promoter with segmented elongation

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md) with $L \ge 1$ segments, let $s_u, k, d_m > 0$ and $s_b, r, d \ge 0$. Write $n_{L+1} = n$ for the number of mature RNAs, and let the state $(n_0, n_1, \dots, n_{L+1})$ have the [stationary law](stationary-law-of-the-telegraph-model-with-segmented-elongation.md) of the model. Let $J$, $D$, $m_i$, $w_{ij}$ and $c_{ij}$, $0 \le i, j \le L + 1$, be as on the page [Lyapunov equation of a telegraph promoter with segmented elongation](lyapunov-equation-of-a-telegraph-promoter-with-segmented-elongation.md).

**Theorem.** The covariance matrix $C$ of $(n_0, n_1, \dots, n_{L+1})$ is the unique real matrix of size $L + 2$ that solves the Lyapunov equation

$$J C + C J^\top + D = 0 ,$$

and its entries are $C_{ij} = c_{ij}$. This is exact and not an approximation, because every rate is an affine function of the state. With the [stationary means](stationary-means-of-a-telegraph-promoter-with-segmented-elongation.md) $\langle n_i \rangle = m_i$ and

$$\alpha = \frac{k + d}{k + d + s_u + s_b}, \qquad \theta = \frac{d_m}{d_m + s_u + s_b},$$

one has in particular

$$\mathrm{Var}(n_0) = \langle n_0 \rangle^2\,\frac{s_b}{s_u}, \qquad \mathrm{Cov}(n_0, n_i) = \langle n_0 \rangle \langle n_i \rangle\,\frac{s_b}{s_u}\,\alpha^i \quad (1 \le i \le L), \qquad \mathrm{Cov}(n_0, n) = \langle n_0 \rangle \langle n \rangle\,\frac{s_b}{s_u}\,\theta\,\alpha^L,$$

and the variance of every count is a Poisson term plus a promoter term,

$$\mathrm{Var}(n_i) = \langle n_i \rangle + \langle n_i \rangle^2\,\frac{s_b}{s_u}\,w_{ii} \qquad (1 \le i \le L + 1).$$

The page [Variance of the mature RNA count in segmented elongation](variance-of-the-mature-rna-count-in-segmented-elongation.md) gives the factor of $\langle n \rangle^2\,s_b/s_u$ in $\mathrm{Var}(n)$ through $\alpha$, $\theta$, the ratio $d_m/(k + d)$ and the weights $w_{ij}$ with $i, j \le L$, which depend only on $\alpha$.

**The case $s_u = 0 < s_b$.** With the same conditions on the other rates, the off state with no polymerases and no mature RNAs is absorbing, the point mass at this state is the only stationary law, and $C = 0$. The Lyapunov equation still has $C = 0$ as its unique solution, since $D = 0$ then. Only the formulas with the ratio $s_b/s_u$, that of $c_{ij}$ among them, have no meaning in this case.

## Remarks

The source's claims beyond the statement above. For $1 \le i, j \le L$ the source gives $\mathrm{Cov}(n_i, n_j)$ through a Gauss hypergeometric function of $1/(2\alpha)$, and for $r > 0$ it obtains the Fano factor of the total nascent count $\sum_{i=1}^L n_i$ from these covariances and the means (not read; unverified). In the bursty limit $r, s_b \to \infty$ with the burst size $b = r/s_b > 0$ fixed, the expressions simplify to sums of binomial coefficients weighted by the burst size (not read; unverified).

## Proof sketch

The stationary law exists and is unique, its coordinates have finite moments, and the generator has mean $0$ on the coordinates and on the products of two centred coordinates. So the means and the covariances are the numbers $m_i$ and $c_{ij}$. The matrix with the entries $c_{ij}$ is the only solution of the Lyapunov equation. The values of the weights $w_{0j}$ give the formulas with the promoter state.

## Depends on

- [The telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md)
- [Stationary law of the telegraph model with segmented elongation](stationary-law-of-the-telegraph-model-with-segmented-elongation.md)
- [Stationary means of a telegraph promoter with segmented elongation](stationary-means-of-a-telegraph-promoter-with-segmented-elongation.md)
- [Lyapunov equation of a telegraph promoter with segmented elongation](lyapunov-equation-of-a-telegraph-promoter-with-segmented-elongation.md): the Lyapunov equation and the numbers $m_i$, $w_{ij}$ and $c_{ij}$.

## Proof depends on

- [Means and covariances of the promoter state and the counts in segmented elongation](means-and-covariances-in-segmented-elongation.md)
- [Promoter weights in segmented elongation](promoter-weights-in-segmented-elongation.md)

## Expansion

- A good expansion compares the statement with Propositions 1 and 2 of the source, and states it in Lean for the stationary law.

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2, Propositions 1 and 2, Equations (2)–(8), and Appendix A, <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674). The formulas with the weights $w_{ij}$, the case $s_u = 0 < s_b$ and the proof from the pages above are derived here.
